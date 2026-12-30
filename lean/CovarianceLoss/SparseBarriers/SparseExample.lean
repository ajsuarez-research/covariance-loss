import CovarianceLoss.GaussianInterval.DistinctCoverage
import CovarianceLoss.GaussianInterval.SingleLevelExample
import CovarianceLoss.SparseBarriers.BarrierLimit
import CovarianceLoss.SparseBarriers.IsolatedBarrier















namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open HarmonicRule (polyaRule abs_le_one_of_sq_eq_one)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u



theorem coe_hitFrom (c : ℝ≥0) (K : Set ℝ) (b : ℝ≥0 → ℝ) :
    (hitFrom c K b : ℝ≥0∞) =
      min (⨅ t ∈ {t : ℝ≥0 | t ∈ Icc c 1 ∧ b t ∈ K}, (t : ℝ≥0∞)) 1 := by
  refine le_antisymm (le_min (le_iInf₂ fun t ht => ?_) ?_) ?_
  · exact ENNReal.coe_le_coe.2 (hitFrom_le_of_mem ht.1.1 ht.2)
  · exact_mod_cast hitFrom_le_one c K b
  · by_cases h : ∃ t ∈ Icc c 1, b t ∈ K
    · have h1 : hitFrom c K b = sInf (Icc c 1 ∩ {t | b t ∈ K}) :=
        Function.hittingBtwn_eq_sInf_of_exists h
      have h2 : (Icc c 1 ∩ {t | b t ∈ K}).Nonempty := h
      rw [h1, ENNReal.coe_sInf h2]
      exact min_le_left _ _
    · rw [hitFrom_eq_one fun u hu h3 => h ⟨u, hu, h3⟩]
      exact min_le_right _ _

section Law

variable {Ω : Type*} {m : MeasurableSpace Ω} {W : Measure Ω} {B C : ℝ≥0 → Ω → ℝ} {K : Set ℝ}
  {c : ℝ≥0}

 
theorem hitLaw_congr (h : ∀ᵐ ω ∂W, ∀ t, C t ω = B t ω) : hitLaw c K C W = hitLaw c K B W := by
  refine Measure.map_congr ?_
  filter_upwards [h] with ω hω
  rw [funext hω]

 
theorem integral_hitFrom_congr (h : ∀ᵐ ω ∂W, ∀ t, C t ω = B t ω) :
    ∫ ω, ((hitFrom c K fun t => C t ω : ℝ≥0) : ℝ) ∂W =
      ∫ ω, ((hitFrom c K fun t => B t ω : ℝ≥0) : ℝ) ∂W := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [funext hω]

 
theorem integral_sq_hitLaw (hB : IsNormalizedBrownian B W) (hK : IsClosed K) (hc : c ≤ 1) :
    Integrable (fun y => y ^ 2) (hitLaw c K B W) ∧
      ∫ y, y ^ 2 ∂(hitLaw c K B W) = ∫ ω, ((hitFrom c K fun t => B t ω : ℝ≥0) : ℝ) ∂W := by
  have hm := measurable_hitValue hB hK hc
  obtain ⟨h1, h2⟩ := integral_sq_stop hB (isStoppingTime_hitFrom hB hK hc)
    fun ω => hitFrom_le_one _ _ _
  rw [hitLaw]
  refine ⟨(integrable_map_measure (by fun_prop) hm.aemeasurable).2 h1, ?_⟩
  rw [integral_map hm.aemeasurable (by fun_prop)]
  exact h2

end Law



theorem tendsto_of_injective {E Y : Type*} [TopologicalSpace Y] {m : ∀ n, (Fin n → E) → ℝ}
    {F : (Σ n, Fin n → E) → Y} {b : Y} (hF : Tendsto F (distinctHistories m) (𝓝 b))
    {y : ∀ n, Fin n → E} (hy : ∀ n, Function.Injective (y n))
    (hm : Tendsto (fun n => m n (y n)) atTop (𝓝 0)) :
    Tendsto (fun n => F ⟨n, y n⟩) atTop (𝓝 b) :=
  hF.comp (tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_comap_iff.2 hm⟩,
    tendsto_principal.2 (Eventually.of_forall hy)⟩)

section Urn

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} {g : E → ℝ}
  {K : Set ℝ} {x : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) (hg : Measurable g)
  {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P] (hK : IsClosed K)
  {Ω : Type*} {m : MeasurableSpace Ω} {W : Measure Ω} {B : ℝ≥0 → Ω → ℝ}



theorem vanishes_wassersteinTwo_urnBarrierRule (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)
    {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c ≤ 1) (hB : IsNormalizedBrownian B W) :
    VanishesInProbability P fun n x => wassersteinTwo
      (centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) n x) (hitLaw c K B W) :=
  DistinctLimits.iid_wasserstein Q₀ ha _
    (fun _ _ hx => barrierRule_opinion_of_injective _ _ _ _ _ hx) hg hg1 hP
    (tendsto_wassersteinTwo_barrierRule Q₀ ha hg hg1 hK hc0 hc1 hB)

 
theorem tendsto_tilt_wassersteinTwo_urnBarrierRule (hg1 : ∀ z, g z ^ 2 = 1)
    (hP : ∫ z, g z ∂P = 0) {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c ≤ 1) (hB : IsNormalizedBrownian B W)
    (h : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      ε ≤ wassersteinTwo (centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) n x)
        (hitLaw c K B W)}) atTop (𝓝 0) :=
  DistinctLimits.wasserstein_tilt Q₀ ha _
    (fun _ _ hx => barrierRule_opinion_of_injective _ _ _ _ _ hx) hg hg1 hP
    (tendsto_wassersteinTwo_barrierRule Q₀ ha hg hg1 hK hc0 hc1 hB) h hε



theorem converges_futureLoss_urnBarrierRule (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)
    {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c ≤ 1) (hB : IsNormalizedBrownian B W) :
    ConvergesInProbability P ((urnBarrierRule Q₀ ha hg c hK).futureLoss g)
      (1 - ∫ ω, ((hitFrom c K fun t => B t ω : ℝ≥0) : ℝ) ∂W) := by
  have := isProbabilityMeasure_hitLaw hB hK hc1
  obtain ⟨h1, h2⟩ := integral_sq_hitLaw hB hK hc1
  rw [← h2]
  exact DistinctLimits.iid_loss Q₀ ha _
    (fun _ _ hx => barrierRule_opinion_of_injective _ _ _ _ _ hx) hg hg1 hP
    (tendsto_wassersteinTwo_barrierRule Q₀ ha hg hg1 hK hc0 hc1 hB) h1




theorem tendsto_coverageProb_isolatedPair (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)
    (hx : IsolatedPair K x) (h : ℝ) :
    Tendsto (fun n => coverageProb P g
      ((urnBarrierRule Q₀ ha hg ((1 / 2 : ℝ≥0) : ℝ) hK).terminalLaw g) n h (2 * normalTail x))
        atTop (𝓝 (ENNReal.ofReal (1 - 2 * normalTail x))) := by
  obtain ⟨Ω, _, W, B, hB⟩ := SingleLevel.exists_isBrownianReal
  obtain ⟨C, hC, -⟩ := exists_isNormalizedBrownian hB
  have := isProbabilityMeasure_halfLaw hC hK
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := lawQuantile_halfLaw hC hK hx
  have ht := normalTail_lt_half hx.three_le
  have hα : 2 * normalTail x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h5 : 2 * normalTail x / 2 = normalTail x := by ring
  have h6 := DistinctLimits.coverage_tilt (ν := halfLaw K C W) Q₀ ha
    (urnBarrierRule Q₀ ha hg ((1 / 2 : ℝ≥0) : ℝ) hK)
    (fun _ _ hy => barrierRule_opinion_of_injective _ _ _ _ _ hy) hg hg1 hP
    (tendsto_wassersteinTwo_barrierRule Q₀ ha hg hg1 hK half_pos' half_le_one hC) hα
    (by rwa [h5]) (by rwa [h5]) h
  have h7 : normalQuantile (1 - 2 * normalTail x / 2) = x := by
    rw [h5, normalTail_eq, sub_sub_cancel, normalQuantile_stdCDF]
  have h8 := (gaussianReal_Icc_normalQuantile hα).1
  rw [h7] at h8
  rwa [h5, h1, h3, h8] at h6

end Urn

section Barriers

variable {z : ℕ → ℝ}

 
def barrierSet (z : ℕ → ℝ) : Set ℝ := ⋃ j, {z j, -z j}

theorem three_mul_pow_le (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) (j : ℕ) :
    3 * 10 ^ j ≤ z j := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [pow_succ]
    linarith [h1 j]

theorem barrier_pos (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) (j : ℕ) : 0 < z j :=
  (by positivity : (0 : ℝ) < 3 * 10 ^ j).trans_le (three_mul_pow_le h0 h1 j)

theorem strictMono_barriers (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) : StrictMono z :=
  strictMono_nat_of_lt_succ fun j => by linarith [h1 j, barrier_pos h0 h1 j]

theorem tendsto_barriers (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) :
    Tendsto z atTop atTop :=
  tendsto_atTop_mono (three_mul_pow_le h0 h1)
    (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))

theorem abs_eq_of_mem_barrierSet (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) {j : ℕ} {y : ℝ}
    (hy : y ∈ ({z j, -z j} : Set ℝ)) : |y| = z j := by
  rcases hy with rfl | hy
  · exact abs_of_pos (barrier_pos h0 h1 j)
  · rw [mem_singleton_iff.1 hy, abs_neg, abs_of_pos (barrier_pos h0 h1 j)]

 
theorem locallyFinite_barriers (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) :
    LocallyFinite fun j => ({z j, -z j} : Set ℝ) := by
  intro y
  refine ⟨Metric.ball y 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_barriers h0 h1).eventually_ge_atTop (|y| + 1))
  refine (finite_Iio N).subset ?_
  rintro j ⟨w, hw, hwy⟩
  by_contra hj
  have h2 := hN j (not_lt.1 hj)
  rw [Metric.mem_ball, Real.dist_eq] at hwy
  rw [← abs_eq_of_mem_barrierSet h0 h1 hw] at h2
  linarith [abs_sub_abs_le_abs_sub w y]

theorem isClosed_barrierSet (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) :
    IsClosed (barrierSet z) :=
  (locallyFinite_barriers h0 h1).isClosed_iUnion fun _ => (toFinite _).isClosed

 
theorem isolatedPair_barrierSet (h0 : 3 ≤ z 0) (h1 : ∀ j, 10 * z j ≤ z (j + 1)) (j : ℕ) :
    IsolatedPair (barrierSet z) (z j) where
  three_le := by
    have h2 := three_mul_pow_le h0 h1 j
    have h3 : (1 : ℝ) ≤ 10 ^ j := one_le_pow₀ (by norm_num)
    linarith
  mem := mem_iUnion.2 ⟨j, mem_insert _ _⟩
  neg_mem := mem_iUnion.2 ⟨j, mem_insert_of_mem _ (mem_singleton _)⟩
  gap y hy hyx := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [abs_eq_of_mem_barrierSet h0 h1 hi] at hyx ⊢
    have h3 : i + 1 ≤ j := (strictMono_barriers h0 h1).lt_iff_lt.1 hyx
    linarith [(strictMono_barriers h0 h1).monotone h3, h1 i]

 
noncomputable def sparseBarrier (j : ℕ) : ℝ := 3 * 10 ^ j

theorem three_le_sparseBarrier_zero : 3 ≤ sparseBarrier 0 := by simp [sparseBarrier]

theorem ten_mul_sparseBarrier_le (j : ℕ) : 10 * sparseBarrier j ≤ sparseBarrier (j + 1) := by
  rw [sparseBarrier, sparseBarrier, pow_succ]
  linarith

 
noncomputable def sparseSet : Set ℝ := barrierSet sparseBarrier

theorem isClosed_sparseSet : IsClosed sparseSet :=
  isClosed_barrierSet three_le_sparseBarrier_zero ten_mul_sparseBarrier_le

theorem isolatedPair_sparseSet (j : ℕ) : IsolatedPair sparseSet (sparseBarrier j) :=
  isolatedPair_barrierSet three_le_sparseBarrier_zero ten_mul_sparseBarrier_le j

 
noncomputable def sparseLevel (j : ℕ) : ℝ := 2 * (1 - stdCDF (sparseBarrier j))

theorem sparseLevel_eq (j : ℕ) : sparseLevel j = 2 * normalTail (sparseBarrier j) := by
  rw [sparseLevel, normalTail_eq]

theorem sparseLevel_mem (j : ℕ) : sparseLevel j ∈ Ioo (0 : ℝ) 1 := by
  have h := normalTail_lt_half (isolatedPair_sparseSet j).three_le
  rw [sparseLevel_eq]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

 
theorem tendsto_sparseLevel : Tendsto sparseLevel atTop (𝓝 0) := by
  have h1 := tendsto_barriers three_le_sparseBarrier_zero ten_mul_sparseBarrier_le
  have h2 : Tendsto (fun j => stdCDF (sparseBarrier j)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).comp h1
  have h3 := (h2.const_sub 1).const_mul 2
  rwa [sub_self, mul_zero] at h3

theorem strictAnti_sparseLevel : StrictAnti sparseLevel := by
  intro i j hij
  have h1 := strictMono_stdCDF
    (strictMono_barriers three_le_sparseBarrier_zero ten_mul_sparseBarrier_le hij)
  rw [sparseLevel, sparseLevel]
  linarith

end Barriers

section Example

open SingleLevel (halfSign measurable_halfSign halfSign_sq integral_halfSign)

variable {a : ℝ} {n : ℕ} {x : Fin n → unitInterval}



noncomputable def sparseRule (ha : 0 < a) : HarmonicRule unitInterval a :=
  urnBarrierRule volume ha measurable_halfSign ((1 / 2 : ℝ≥0) : ℝ) isClosed_sparseSet





def Switched (Q : HarmonicRule unitInterval a) (n : ℕ) (x : Fin n → unitInterval) : Prop :=
  ∃ (i k : ℕ) (hk : k < i) (hi : i < n), FirstRepeat (hk.trans hi) x ∧
    1 / 2 ≤ 1 - (a + k) / (a + i) ∧
    (uIcc
      (√k * (∫ y, halfSign y ∂(Q.opinion i (restrictHistory hi.le x)) -
        ∫ y, halfSign y ∂(Q.opinion k (restrictHistory (hk.trans hi).le x))))
      (√k * (∫ y, halfSign y ∂(Q.opinion (i + 1) (restrictHistory hi x)) -
        ∫ y, halfSign y ∂(Q.opinion k (restrictHistory (hk.trans hi).le x)))) ∩
          sparseSet).Nonempty

theorem coe_half : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; rfl

theorem switched_iff_mem (Q : HarmonicRule unitInterval a) :
    Switched Q n x ↔
      x ∈ barrierEvent (Q.predictiveMean halfSign) a ((1 / 2 : ℝ≥0) : ℝ) sparseSet n := by
  rw [coe_half]
  rfl

theorem switched_iff (ha : 0 < a) :
    Switched (sparseRule ha) n x ↔ x ∈ barrierEvent
      ((polyaRule volume ha).predictiveMean halfSign) a ((1 / 2 : ℝ≥0) : ℝ) sparseSet n :=
  (switched_iff_mem _).trans
    (mem_barrierEvent_barrierRule_iff _ ha.le measurable_halfSign _ isClosed_sparseSet)



theorem measurableSet_switched (ha : 0 < a) (n : ℕ) :
    MeasurableSet {x : Fin n → unitInterval | Switched (sparseRule ha) n x} := by
  simp only [switched_iff_mem]
  exact measurableSet_barrierEvent ((sparseRule ha).measurable_predictiveMean measurable_halfSign) a
    _ isClosed_sparseSet n

 
theorem sparseRule_opinion_of_injective (ha : 0 < a) (n : ℕ) (x : Fin n → unitInterval)
    (hx : Function.Injective x) :
    (sparseRule ha).opinion n x = (polyaRule volume ha).opinion n x :=
  barrierRule_opinion_of_injective _ ha.le measurable_halfSign _ isClosed_sparseSet hx

 
theorem sparseRule_opinion_zero (ha : 0 < a) (x : Fin 0 → unitInterval) :
    (sparseRule ha).opinion 0 x = volume := by
  rw [sparseRule_opinion_of_injective ha 0 x fun i => i.elim0, HarmonicRule.polyaRule_opinion]
  simp [div_self ha.ne']

 
theorem smoothing_of_not_switched (ha : 0 < a) (hx : ¬Switched (sparseRule ha) n x)
    (y : unitInterval) : (sparseRule ha).smoothing n (x, y) = Measure.dirac y := by
  rw [switched_iff] at hx
  rw [sparseRule, barrierRule_smoothing_of_notMem _ _ _ _ _ hx, HarmonicRule.polyaRule_smoothing]

 
theorem smoothing_of_switched (ha : 0 < a) (hx : Switched (sparseRule ha) n x) (y : unitInterval) :
    (sparseRule ha).smoothing n (x, y) = (sparseRule ha).opinion n x := by
  rw [switched_iff] at hx
  rw [sparseRule, barrierRule_smoothing_of_mem _ _ _ _ _ hx]

variable {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω} {B : ℝ≥0 → Ω → ℝ}






theorem sparse_barrier_law (hB : IsBrownianReal B W) :
    (∀ j,
      W.real {ω | sparseBarrier j < B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω} <
        sparseLevel j / 2 ∧
      sparseLevel j / 2 <
        W.real {ω | sparseBarrier j ≤ B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω} ∧
      W.real {ω | B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω < -sparseBarrier j} <
        sparseLevel j / 2 ∧
      sparseLevel j / 2 <
        W.real {ω | B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω ≤ -sparseBarrier j}) ∧
    (∀ j,
      lawQuantile (W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω)
        (sparseLevel j / 2) = -sparseBarrier j ∧
      ContinuousAt (lawQuantile (W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω))
        (sparseLevel j / 2) ∧
      lawQuantile (W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω)
        (1 - sparseLevel j / 2) = sparseBarrier j ∧
      ContinuousAt (lawQuantile (W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω))
        (1 - sparseLevel j / 2)) ∧
    ∫ ω, B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω ^ 2 ∂W =
      ∫ ω, ((hitFrom (1 / 2) sparseSet fun t => B t ω : ℝ≥0) : ℝ) ∂W ∧
    ∫ ω, ((hitFrom (1 / 2) sparseSet fun t => B t ω : ℝ≥0) : ℝ) ∂W < 1 := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  have hS := isClosed_sparseSet
  have h0 (j : ℕ) : sparseLevel j / 2 = normalTail (sparseBarrier j) := by
    rw [sparseLevel_eq]
    ring
  have h1 : halfLaw sparseSet C W =
      W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω := hitLaw_congr h
  have h2 (A : Set ℝ) : W.real {ω | (hitValue (1 / 2) sparseSet fun t => C t ω) ∈ A} =
      W.real {ω | B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω ∈ A} := by
    refine measureReal_congr ?_
    filter_upwards [h] with ω hω
    change (hitValue (1 / 2) sparseSet fun t => C t ω) ∈ A ↔
      (hitValue (1 / 2) sparseSet fun t => B t ω) ∈ A
    rw [funext hω]
  refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩
  · have hj := isolatedPair_sparseSet j
    obtain ⟨h3, h4⟩ := real_hitValue_neg hC hS hj
    have h5 := real_lt_hitValue_lt hC hj.pos hj.mem
    have h6 := lt_real_le_hitValue hC hS hj.three_le hj.mem hj.gap_below
    rw [h0]
    exact ⟨(h2 (Ioi _)).symm.trans_lt h5, h6.trans_eq (h2 (Ici _)),
      (h2 (Iio _)).symm.trans_lt h3, h4.trans_eq (h2 (Iic _))⟩
  · obtain ⟨⟨h3, h4⟩, h5, h6⟩ := lawQuantile_halfLaw hC hS (isolatedPair_sparseSet j)
    rw [h0, ← h1]
    exact ⟨h3, h4, h5, h6⟩
  · have h3 := (integral_sq_stop hC (isStoppingTime_hitFrom hC hS half_le_one)
      fun ω => hitFrom_le_one _ _ _).2
    rw [← integral_hitFrom_congr h, ← h3]
    refine integral_congr_ae ?_
    filter_upwards [h] with ω hω
    change (hitValue (1 / 2) sparseSet fun t => B t ω) ^ 2 =
      (hitValue (1 / 2) sparseSet fun t => C t ω) ^ 2
    rw [funext hω]
  · rw [← integral_hitFrom_congr h]
    exact integral_hitFrom_lt_one hC hS (isolatedPair_sparseSet 0)




theorem sparse_barrier_display (hB : IsBrownianReal B W) (j : ℕ) :
    2 * normalTail (sparseBarrier j) - 2 * normalTail (√2 * sparseBarrier j) -
        2 * normalTail (√2 * (9 / 10 * sparseBarrier j)) ≤
      W.real {ω | sparseBarrier j ≤ B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω} ∧
    (2 - 2 * Real.exp (-(sparseBarrier j ^ 2 / 2)) -
        2 * Real.exp (-(31 / 100 * sparseBarrier j ^ 2))) * normalTail (sparseBarrier j) ≤
      2 * normalTail (sparseBarrier j) - 2 * normalTail (√2 * sparseBarrier j) -
        2 * normalTail (√2 * (9 / 10 * sparseBarrier j)) ∧
    normalTail (sparseBarrier j) <
      (2 - 2 * Real.exp (-(sparseBarrier j ^ 2 / 2)) -
        2 * Real.exp (-(31 / 100 * sparseBarrier j ^ 2))) * normalTail (sparseBarrier j) := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  have hj := isolatedPair_sparseSet j
  refine ⟨?_, ?_, lt_mul_of_one_lt_left (normalTail_pos _) (one_lt_two_sub_exp hj.three_le)⟩
  · refine (le_real_le_hitValue hC isClosed_sparseSet hj.pos hj.mem hj.gap_below).trans_eq ?_
    refine measureReal_congr ?_
    filter_upwards [h] with ω hω
    change sparseBarrier j ≤ (hitValue (1 / 2) sparseSet fun t => C t ω) ↔
      sparseBarrier j ≤ (hitValue (1 / 2) sparseSet fun t => B t ω)
    rw [funext hω]
  · linarith [normalTail_sqrt_two_mul_le hj.pos.le,
      normalTail_sqrt_two_mul_nine_tenths_le hj.pos.le]




theorem sparse_barrier_path (hB : IsBrownianReal B W) :
    ∀ᵐ ω ∂W, B (1 / 2) ω ∉ sparseSet ∧ B 1 ω ∉ sparseSet ∧
      ((hitFrom (1 / 2) sparseSet fun t => B t ω) = 1 →
        ∃ δ > 0, ∀ t ∈ Icc (1 / 2 : ℝ≥0) 1, ∀ y ∈ sparseSet, δ ≤ |B t ω - y|) ∧
      ((hitFrom (1 / 2) sparseSet fun t => B t ω) < 1 →
        B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω ∈ sparseSet ∧
        ∀ v, (hitFrom (1 / 2) sparseSet fun t => B t ω) < v →
          (∃ u ∈ Ioo (hitFrom (1 / 2) sparseSet fun t => B t ω) v,
            B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω < B u ω) ∧
          ∃ u ∈ Ioo (hitFrom (1 / 2) sparseSet fun t => B t ω) v,
            B u ω < B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω) := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  have hS := isClosed_sparseSet
  have hc : sparseSet.Countable := countable_iUnion fun _ => (toFinite _).countable
  filter_upwards [h, ae_notMem_of_countable hC hc half_pos'.ne',
    ae_notMem_of_countable hC hc one_ne_zero,
    ae_crosses_after hC (isStoppingTime_hitFrom hC hS half_le_one)] with ω hω h1 h2 h3
  have h4 : (fun t => B t ω) = fun t => C t ω := (funext hω).symm
  rw [h4, ← hω, ← hω]
  simp only [← hω]
  exact ⟨h1, h2, fun h5 => exists_pos_le_dist hS (hC.continuous ω) half_le_one h5 h2,
    fun h5 => ⟨hitFrom_mem_of_lt hS (hC.continuous ω) h5, h3⟩⟩











theorem sparse_barrier_example (ha : 0 < a) (hB : IsBrownianReal B W) :
    (∀ x, (sparseRule ha).opinion 0 x = volume) ∧
    (∀ (n : ℕ) (x : Fin n → unitInterval),
      ((sparseRule ha).smoothing n).sectR x ∘ₘ (sparseRule ha).opinion n x =
        (sparseRule ha).opinion n x) ∧
    (∀ n : ℕ, MeasurableSet {x : Fin n → unitInterval | Switched (sparseRule ha) n x}) ∧
    (∀ (n : ℕ) (x : Fin n → unitInterval) (y : unitInterval),
      (¬Switched (sparseRule ha) n x →
        (sparseRule ha).smoothing n (x, y) = Measure.dirac y) ∧
      (Switched (sparseRule ha) n x →
        (sparseRule ha).smoothing n (x, y) = (sparseRule ha).opinion n x)) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      Tendsto (fun n : ℕ => √n * (∫ y, halfSign y ∂((sparseRule ha).opinion n (samplePrefix n ω)) -
        empMean halfSign n (samplePrefix n ω))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ y, halfSign y ∂((sparseRule ha).opinion n (samplePrefix n ω))) atTop
        (𝓝 0) ∧
      Tendsto (fun n : ℕ => Var[halfSign; (sparseRule ha).opinion n (samplePrefix n ω)]) atTop
        (𝓝 1)) ∧
    (VanishesInProbability (volume : Measure unitInterval) fun n x =>
      wassersteinTwo (centredErrorLaw ((sparseRule ha).terminalLaw halfSign) n x)
        (W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω)) ∧
    (∀ (h : ℝ) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => localTilt volume (score volume halfSign) n h) {x |
        ε ≤ wassersteinTwo (centredErrorLaw ((sparseRule ha).terminalLaw halfSign) n x)
          (W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω)}) atTop (𝓝 0)) ∧
    (∀ (j : ℕ) (h : ℝ), Tendsto (fun n =>
      coverageProb volume halfSign ((sparseRule ha).terminalLaw halfSign) n h (sparseLevel j)) atTop
        (𝓝 (ENNReal.ofReal (1 - sparseLevel j)))) ∧
    ConvergesInProbability (volume : Measure unitInterval) ((sparseRule ha).futureLoss halfSign)
      (1 - ∫ ω, ((hitFrom (1 / 2) sparseSet fun t => B t ω : ℝ≥0) : ℝ) ∂W) ∧
    0 < 1 - ∫ ω, ((hitFrom (1 / 2) sparseSet fun t => B t ω : ℝ≥0) : ℝ) ∂W := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  have h1 : hitLaw (1 / 2) sparseSet C W =
      W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω := hitLaw_congr h
  refine ⟨sparseRule_opinion_zero ha, (sparseRule ha).invariant, measurableSet_switched ha,
    fun n x y => ⟨fun hx => smoothing_of_not_switched ha hx y,
      fun hx => smoothing_of_switched ha hx y⟩, ?_, ?_, fun t ε hε => ?_, fun j t => ?_, ?_, ?_⟩
  · filter_upwards [DistinctLimits.ae_displacement (P := volume) volume ha (sparseRule ha)
      (sparseRule_opinion_of_injective ha) measurable_halfSign halfSign_sq,
      DistinctLimits.ae_mean_variance (P := volume) volume ha (sparseRule ha)
        (sparseRule_opinion_of_injective ha) measurable_halfSign halfSign_sq integral_halfSign]
      with ω h2 h3 using ⟨h2, h3⟩
  · rw [← h1]
    exact vanishes_wassersteinTwo_urnBarrierRule volume ha measurable_halfSign isClosed_sparseSet
      halfSign_sq integral_halfSign half_pos' half_le_one hC
  · rw [← h1]
    exact tendsto_tilt_wassersteinTwo_urnBarrierRule volume ha measurable_halfSign
      isClosed_sparseSet halfSign_sq integral_halfSign half_pos' half_le_one hC t hε
  · rw [sparseLevel_eq]
    exact tendsto_coverageProb_isolatedPair volume ha measurable_halfSign isClosed_sparseSet
      halfSign_sq integral_halfSign (isolatedPair_sparseSet j) t
  · rw [← integral_hitFrom_congr h]
    exact converges_futureLoss_urnBarrierRule volume ha measurable_halfSign isClosed_sparseSet
      halfSign_sq integral_halfSign half_pos' half_le_one hC
  · linarith [(sparse_barrier_law hB).2.2.2]




theorem sparse_barrier_deterministic (ha : 0 < a) (hB : IsBrownianReal B W)
    {y : ∀ n, Fin n → unitInterval} (hy : ∀ n, Function.Injective (y n))
    (hm : Tendsto (fun n => (sparseRule ha).predictiveMean halfSign n (y n)) atTop (𝓝 0)) :
    Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((sparseRule ha).terminalLaw halfSign) n (y n))
        (W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  have h1 : hitLaw (1 / 2) sparseSet C W =
      W.map fun ω => B (hitFrom (1 / 2) sparseSet fun t => B t ω) ω := hitLaw_congr h
  have h2 := tendsto_wassersteinTwo_barrierRule volume ha measurable_halfSign halfSign_sq
    isClosed_sparseSet half_pos' half_le_one hC
  rw [← h1]
  exact tendsto_of_injective h2 hy hm



theorem sparse_barrier_tilt (ha : 0 < a) (h : ℝ) :
    (∀ n, ∀ᵐ y ∂(Measure.pi fun _ : Fin n => localTilt volume (score volume halfSign) n h),
      Function.Injective y) ∧
    (∀ η > 0,
      Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt volume (score volume halfSign) n h)
        {y | η ≤ |(sparseRule ha).predictiveMean halfSign n y|}) atTop (𝓝 0)) ∧
    ∀ η > 0,
      Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt volume (score volume halfSign) n h)
        {y | η ≤ |Var[halfSign; (sparseRule ha).opinion n y] - 1|}) atTop (𝓝 0) := by
  have h1 := sparseRule_opinion_of_injective ha
  generalize sparseRule ha = R at h1 ⊢
  refine ⟨fun n => ae_injective_pi _ n, fun η hη => ?_, fun η hη => ?_⟩
  · exact DistinctLimits.mean_tilt (P := volume) volume ha R h1 measurable_halfSign halfSign_sq
      integral_halfSign h hη
  · exact DistinctLimits.variance_tilt (P := volume) volume ha R h1 measurable_halfSign halfSign_sq
      integral_halfSign h hη






theorem accumulation_does_not_suffice (ha : 0 < a) :
    range sparseLevel ⊆ Ioo 0 1 ∧ (0 : ℝ) ∈ closure (range sparseLevel) ∧
    0 < Var[halfSign; (volume : Measure unitInterval)] ∧
    (∀ (n : ℕ) (x : Fin n → unitInterval),
      Var[halfSign; (sparseRule ha).opinion n x] ≤ Var[halfSign; volume]) ∧
    LocalCoverage volume halfSign ((sparseRule ha).terminalLaw halfSign) (range sparseLevel) ∧
    ¬ConvergesInProbability (volume : Measure unitInterval) ((sparseRule ha).futureLoss halfSign)
      0 := by
  obtain ⟨Ω, _, W, B, hB⟩ := SingleLevel.exists_isBrownianReal
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3⟩ := sparse_barrier_example ha hB
  have h4 : Var[halfSign; (volume : Measure unitInterval)] = 1 := by
    rw [variance_of_integral_eq_zero measurable_halfSign.aemeasurable integral_halfSign]
    simp only [halfSign_sq, integral_const, probReal_univ, one_smul]
  refine ⟨range_subset_iff.2 sparseLevel_mem,
    mem_closure_of_tendsto tendsto_sparseLevel (Eventually.of_forall mem_range_self),
    h4 ▸ one_pos, fun n x => ?_, ?_, fun h5 => ?_⟩
  · rw [h4, (sparseRule ha).variance_opinion_of_sq_eq_one measurable_halfSign halfSign_sq]
    exact sub_le_self _ (sq_nonneg _)
  · rintro h _ ⟨j, rfl⟩
    exact (h1 j h).liminf_eq.ge
  · exact h3.ne (h5.unique h2)

end Example

end CovarianceLoss.SparseBarriers
