import CovarianceLoss.GaussianInterval.BrownianBridge
import CovarianceLoss.GaussianInterval.BrownianCrossing












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology BoundedContinuousFunction

section PathLaw

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {z : ℝ}

 
abbrev StartPath : Type := {b : ℝ≥0 → ℝ // Continuous b ∧ b 0 = 0}

 
def IsNormalizedBrownian.path (hB : IsNormalizedBrownian B P) (ω : Ω) : StartPath :=
  ⟨fun t => B t ω, hB.continuous ω, hB.zero ω⟩

theorem IsNormalizedBrownian.measurable_path (hB : IsNormalizedBrownian B P) :
    Measurable hB.path :=
  (Measurable.of_eval hB.measurable).subtype_mk



theorem IsNormalizedBrownian.map_path_eq (hB : IsNormalizedBrownian B P)
    (hB' : IsNormalizedBrownian B' P') : P.map hB.path = P'.map hB'.path := by
  have hm : Measurable fun ω t => B t ω := Measurable.of_eval hB.measurable
  have hm' : Measurable fun ω t => B' t ω := Measurable.of_eval hB'.measurable
  have h1 : P.map (fun ω t => B t ω) = P'.map (fun ω t => B' t ω) := by
    refine IsProjectiveLimit.unique (P := BrownianReal.projectiveFamily) (fun I => ?_) fun I => ?_
    · rw [Measure.map_map (Finset.measurable_restrict I) hm]
      exact (hB.isPreBrownian.hasLaw I).map_eq
    · rw [Measure.map_map (Finset.measurable_restrict I) hm']
      exact (hB'.isPreBrownian.hasLaw I).map_eq
  ext S hS
  obtain ⟨S', hS', rfl⟩ := hS
  have h2 : MeasurableSet (Subtype.val ⁻¹' S' : Set StartPath) := measurable_subtypeVal hS'
  rw [Measure.map_apply hB.measurable_path h2, Measure.map_apply hB'.measurable_path h2]
  have h3 := congrArg (fun μ => μ S') h1
  rwa [Measure.map_apply hm hS', Measure.map_apply hm' hS'] at h3

 
theorem IsNormalizedBrownian.coordinate (hB : IsNormalizedBrownian B P) :
    IsNormalizedBrownian (fun t (b : StartPath) => b.1 t) (P.map hB.path) := by
  have hm (t : ℝ≥0) : Measurable fun b : StartPath => b.1 t :=
    (measurable_pi_apply t).comp measurable_subtypeVal
  refine ⟨⟨fun I => ?_⟩, hm, fun b => b.2.1, fun b => b.2.2⟩
  have h1 : Measurable fun b : StartPath => I.restrict fun t => b.1 t :=
    Measurable.of_eval fun i : I => hm i
  refine ⟨h1.aemeasurable, ?_⟩
  rw [Measure.map_map h1 hB.measurable_path]
  exact (hB.isPreBrownian.hasLaw I).map_eq

 
theorem IsNormalizedBrownian.map_stopValue_eq (hB : IsNormalizedBrownian B P)
    (hB' : IsNormalizedBrownian B' P') (hz : 0 < z) :
    P.map (fun ω => stopValue z fun t => B t ω) =
      P'.map (fun ω => stopValue z fun t => B' t ω) := by
  have h1 : Measurable fun b : StartPath => stopValue z b.1 :=
    hB.coordinate.measurable_stopValue hz
  have h2 := congrArg (Measure.map fun b : StartPath => stopValue z b.1) (hB.map_path_eq hB')
  rwa [Measure.map_map h1 hB.measurable_path, Measure.map_map h1 hB'.measurable_path] at h2

theorem stopTime_neg (z : ℝ) (b : ℝ≥0 → ℝ) : stopTime z (-b) = stopTime z b := by
  have h1 : (-b) ⁻¹' {x | |x| = z} = b ⁻¹' {x | |x| = z} := by
    ext t
    simp only [mem_preimage, Pi.neg_apply, mem_ofPred_eq, abs_neg]
  have h2 : (∃ t ∈ Icc (0 : ℝ≥0) 1, (-b) t ∈ {x : ℝ | |x| = z}) =
      ∃ t ∈ Icc (0 : ℝ≥0) 1, b t ∈ {x : ℝ | |x| = z} := by
    simp only [Pi.neg_apply, mem_ofPred_eq, abs_neg]
  rw [stopTime_eq_hitTime, stopTime_eq_hitTime, hitTime, hitTime, Function.hittingBtwn,
    Function.hittingBtwn, h1]
  classical exact ite_congr h2 (fun _ => rfl) fun _ => rfl

theorem stopValue_neg (z : ℝ) (b : ℝ≥0 → ℝ) : stopValue z (-b) = -stopValue z b := by
  rw [stopValue, stopValue, stopTime_neg, Pi.neg_apply]

 
theorem IsNormalizedBrownian.map_neg_stopValue (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    P.map (fun ω => -stopValue z fun t => B t ω) =
      P.map (fun ω => stopValue z fun t => B t ω) := by
  have h1 := hB.neg.map_stopValue_eq hB hz
  have h2 (ω : Ω) : stopValue z (fun t => (-B) t ω) = -stopValue z fun t => B t ω :=
    stopValue_neg z fun t => B t ω
  simpa only [h2] using h1

end PathLaw

section Atoms

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {z : ℝ}

 
theorem abs_stopValue_eq_iff {b : ℝ≥0 → ℝ} (hb : Continuous b) :
    |stopValue z b| = z ↔ ∃ u ≤ 1, |b u| = z :=
  hitTime_mem_iff (isClosed_abs_eq z) hb

 
theorem IsNormalizedBrownian.real_stopValue_eq (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    P.real {ω | (stopValue z fun t => B t ω) = z} = P.real {ω | ∃ u ≤ 1, |B u ω| = z} / 2 ∧
      P.real {ω | (stopValue z fun t => B t ω) = -z} =
        P.real {ω | ∃ u ≤ 1, |B u ω| = z} / 2 := by
  have := hB.isProbabilityMeasure
  have hm := hB.measurable_stopValue hz
  have h1 : P.real {ω | (stopValue z fun t => B t ω) = -z} =
      P.real {ω | (stopValue z fun t => B t ω) = z} := by
    have h2 := congrArg (fun μ => μ.real {x : ℝ | x = z}) (hB.map_neg_stopValue hz)
    have h3 : MeasurableSet {x : ℝ | x = z} := measurableSet_singleton z
    have h5 : Measurable fun ω => -stopValue z fun t => B t ω := hm.neg
    beta_reduce at h2
    rw [map_measureReal_apply h5 h3, map_measureReal_apply hm h3] at h2
    refine Eq.trans (congrArg P.real ?_) h2
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    exact neg_eq_iff_eq_neg.symm
  have h4 : {ω | ∃ u ≤ 1, |B u ω| = z} =
      {ω | (stopValue z fun t => B t ω) = z} ∪ {ω | (stopValue z fun t => B t ω) = -z} := by
    ext ω
    rw [mem_ofPred_eq, ← abs_stopValue_eq_iff (hB.continuous ω), mem_union, mem_ofPred_eq,
      mem_ofPred_eq, abs_eq hz.le]
  have h5 : Disjoint {ω | (stopValue z fun t => B t ω) = z}
      {ω | (stopValue z fun t => B t ω) = -z} := by
    refine Set.disjoint_left.2 fun ω h h' => ?_
    rw [mem_ofPred_eq] at h h'
    linarith
  rw [h4, measureReal_union h5 (hm (measurableSet_singleton (-z))), h1]
  exact ⟨by ring, by ring⟩

theorem heat_pos {v : ℝ≥0} (hv : v ≠ 0) {F : ℝ →ᵇ ℝ} (h0 : ∀ y, 0 ≤ F y) {y₀ : ℝ}
    (h1 : 0 < F y₀) (x : ℝ) : 0 < heat v F x := by
  have hc : Continuous fun y => F (x + y) := F.continuous.comp (continuous_const.add continuous_id)
  have hi : Integrable (fun y => F (x + y)) (gaussianReal 0 v) :=
    (integrable_const ‖F‖).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun y => F.norm_coe_le_norm _)
  rw [heat, integral_pos_iff_support_of_nonneg (fun y => h0 _) hi, pos_iff_ne_zero]
  intro h
  have h4 : (Function.support fun y => F (x + y)).Nonempty :=
    ⟨y₀ - x, by rw [Function.mem_support, add_sub_cancel]; exact h1.ne'⟩
  exact (hc.isOpen_support.measure_pos volume h4).ne' (gaussianReal_absolutelyContinuous' 0 hv h)



theorem IsNormalizedBrownian.real_inter_endpoint_pos (hB : IsNormalizedBrownian B P) (hz : 0 < z)
    {A : Set Ω}
    (hA : MeasurableSet[(hB.isStoppingTime_hitTime (isClosed_abs_eq z)).measurableSpace] A)
    (hlt : ∀ ω ∈ A, (stopTime z fun t => B t ω) < 1) (hpos : 0 < P.real A) :
    0 < P.real (A ∩ {ω | |B 1 ω| < z}) := by
  have := hB.isProbabilityMeasure
  have hT := hB.isStoppingTime_hitTime (isClosed_abs_eq z)
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  have hF0 (y : ℝ) : 0 ≤ bump 0 z hz.le y := le_max_left _ _
  have hF1 : 0 < bump 0 z hz.le 0 := by
    rw [bump_apply, sub_zero, abs_zero, sub_zero, max_eq_right hz.le]
    exact hz
  have h1 := hB.setIntegral_heat hT (fun ω => hitTime_le_one _ _) hA (bump 0 z hz.le)
  have hi1 := hB.integrable_heat_time (bump 0 z hz.le) (measurable_of_isStoppingTime hT)
  have h2 : 0 < ∫ ω in A, bump 0 z hz.le (B 1 ω) ∂P := by
    have h3 : ∀ᵐ ω ∂(P.restrict A), 0 ≤ heat (1 - hitTime {x | |x| = z} fun t => B t ω)
        (bump 0 z hz.le) (B (hitTime {x | |x| = z} fun t => B t ω) ω) :=
      ae_of_all _ fun ω => integral_nonneg fun y => hF0 _
    rw [h1, setIntegral_pos_iff_support_of_nonneg_ae h3 hi1.integrableOn]
    refine ((ENNReal.toReal_pos_iff.1 hpos).1).trans_le (measure_mono fun ω hω => ⟨?_, hω⟩)
    refine (heat_pos ?_ hF0 hF1 _).ne'
    exact (tsub_pos_of_lt (hlt ω hω)).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω => hF0 _)
    (hB.integrable_bcf _ 1).integrableOn] at h2
  refine ENNReal.toReal_pos (h2.trans_le (measure_mono ?_)).ne' (measure_ne_top _ _)
  rintro ω ⟨hω1, hω2⟩
  refine ⟨hω2, ?_⟩
  by_contra h3
  have h4 : z ≤ |B 1 ω| := not_lt.1 h3
  refine hω1 (?_ : bump 0 z hz.le (B 1 ω) = 0)
  rw [bump_apply, sub_zero]
  exact max_eq_left (by linarith)

 
theorem IsNormalizedBrownian.real_stopTime_lt_one_pos (hB : IsNormalizedBrownian B P)
    (hz : 0 < z) : 0 < P.real {ω | (stopTime z fun t => B t ω) < 1} := by
  have := hB.isProbabilityMeasure
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have ho : IsOpen {x : ℝ | z < |x|} := isOpen_lt continuous_const continuous_abs
  have h1 : gaussianReal 0 (1 / 2 : ℝ≥0) {x : ℝ | z < |x|} ≠ 0 := fun h =>
    (ho.measure_pos volume ⟨z + 1, by
      rw [mem_ofPred_eq, abs_of_pos (by linarith)]
      linarith⟩).ne' (gaussianReal_absolutelyContinuous' 0 hv h)
  rw [← (hB.isPreBrownian.hasLaw_eval (1 / 2)).map_eq,
    Measure.map_apply (hB.measurable _) ho.measurableSet] at h1
  refine ENNReal.toReal_pos ((pos_iff_ne_zero.2 h1).trans_le (measure_mono ?_)).ne'
    (measure_ne_top _ _)
  intro ω hω
  have h2 : (stopTime z fun t => B t ω) ≤ 1 / 2 :=
    stopTime_le_of_le_abs hz (hB.continuous ω) (hB.zero ω) (by norm_num) (le_of_lt hω)
  exact h2.trans_lt (by norm_num)



theorem IsNormalizedBrownian.real_hit_inter_pos (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    0 < P.real ({ω | ∃ u ≤ 1, |B u ω| = z} ∩ {ω | |B 1 ω| < z}) := by
  have := hB.isProbabilityMeasure
  have hT := hB.isStoppingTime_hitTime (isClosed_abs_eq z)
  have h1 : MeasurableSet[hT.measurableSpace] {ω | (stopTime z fun t => B t ω) < 1} := by
    refine MeasurableSet.congr (hT.measurableSet_lt' 1) ?_
    ext ω
    exact WithTop.coe_lt_coe
  refine (hB.real_inter_endpoint_pos hz h1 (fun ω hω => hω)
    (hB.real_stopTime_lt_one_pos hz)).trans_le (measureReal_mono ?_)
  refine inter_subset_inter_left _ fun ω hω => ?_
  by_contra h2
  refine absurd (hitTime_eq_one (K := {x : ℝ | |x| = z}) (b := fun t => B t ω) fun u hu hu' =>
    h2 ⟨u, hu, hu'⟩) (ne_of_lt hω)

 
theorem IsNormalizedBrownian.real_le_abs_lt_real_hit (hB : IsNormalizedBrownian B P)
    (hz : 0 < z) : P.real {ω | z ≤ |B 1 ω|} < P.real {ω | ∃ u ≤ 1, |B u ω| = z} := by
  have := hB.isProbabilityMeasure
  have h1 : MeasurableSet {ω | |B 1 ω| < z} :=
    measurableSet_lt (continuous_abs.measurable.comp (hB.measurable 1)) measurable_const
  have h2 := measureReal_inter_add_sdiff (μ := P) (s := {ω | ∃ u ≤ 1, |B u ω| = z}) h1
  have h3 : P.real {ω | z ≤ |B 1 ω|} ≤
      P.real ({ω | ∃ u ≤ 1, |B u ω| = z} \ {ω | |B 1 ω| < z}) := by
    refine measureReal_mono fun ω hω => ⟨?_, fun h => (not_lt.2 (show z ≤ |B 1 ω| from hω)) h⟩
    exact exists_abs_eq hz (hB.continuous ω) (hB.zero ω) hω
  linarith [hB.real_hit_inter_pos hz]

 
theorem IsNormalizedBrownian.half_lt_real_stopValue (hB : IsNormalizedBrownian B P)
    (hz : 0 < z) : (gaussianReal 0 1).real {x | z ≤ |x|} / 2 <
      P.real {ω | (stopValue z fun t => B t ω) = z} := by
  have h1 : MeasurableSet {x : ℝ | z ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have h2 : (gaussianReal 0 1).real {x | z ≤ |x|} = P.real {ω | z ≤ |B 1 ω|} := by
    rw [← (hB.isPreBrownian.hasLaw_eval 1).map_eq, map_measureReal_apply (hB.measurable 1) h1]
    rfl
  rw [(hB.real_stopValue_eq hz).1, h2]
  linarith [hB.real_le_abs_lt_real_hit hz]

 
theorem IsNormalizedBrownian.real_hit_eq (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    P.real {ω | ∃ u ≤ 1, |B u ω| = z} = 1 - interiorMass z := by
  have := hB.isProbabilityMeasure
  have h1 := hB.real_survive_and_mem hz MeasurableSet.univ
  have h2 : {ω | ∃ u ≤ 1, |B u ω| = z} = {ω | (∀ u ≤ 1, |B u ω| < z) ∧ B 1 ω ∈ univ}ᶜ := by
    ext ω
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, ← abs_stopValue_eq_iff (hB.continuous ω),
      ← abs_stopValue_lt_iff hz (hB.continuous ω) (hB.zero ω)]
    simp only [mem_univ, and_true, not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm
      (GaussianInterval.abs_stopValue_le hz (hB.continuous ω) (hB.zero ω)) h⟩
  have h3 : MeasurableSet {ω | (∀ u ≤ 1, |B u ω| < z) ∧ B 1 ω ∈ univ} := by
    simpa only [mem_univ, and_true] using hB.measurableSet_survive z
  rw [h2, probReal_compl_eq_one_sub h3, h1, univ_inter, interiorMass,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]



theorem IsNormalizedBrownian.stopLaw_eq (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    stopLaw z B P = exitMeasure z := by
  have := hB.isProbabilityMeasure
  have hm := hB.measurable_stopValue hz
  have hS := hB.measurableSet_survive z
  have h1 : (P.restrict {ω | ∀ u ≤ 1, |B u ω| < z}).map (fun ω => stopValue z fun t => B t ω) =
      surviveLaw z B P := by
    rw [surviveLaw]
    refine Measure.map_congr ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => ?_))
    change B (stopTime z fun t => B t ω) ω = B 1 ω
    rw [stopTime_eq_one hω]
  have h2 : {ω | ∀ u ≤ 1, |B u ω| < z}ᶜ =
      {ω | (stopValue z fun t => B t ω) = -z} ∪ {ω | (stopValue z fun t => B t ω) = z} := by
    ext ω
    rw [mem_compl_iff, mem_ofPred_eq, ← abs_stopValue_lt_iff hz (hB.continuous ω) (hB.zero ω),
      mem_union, mem_ofPred_eq, mem_ofPred_eq, or_comm, ← abs_eq hz.le, not_lt]
    exact ⟨fun h => le_antisymm
      (GaussianInterval.abs_stopValue_le hz (hB.continuous ω) (hB.zero ω)) h, fun h => h.ge⟩
  have hd : Disjoint {ω | (stopValue z fun t => B t ω) = -z}
      {ω | (stopValue z fun t => B t ω) = z} := by
    refine Set.disjoint_left.2 fun ω h h' => ?_
    rw [mem_ofPred_eq] at h h'
    linarith
  have h3 (c : ℝ) (hc : P.real {ω | (stopValue z fun t => B t ω) = c} = atomMass z) :
      (P.restrict {ω | (stopValue z fun t => B t ω) = c}).map
        (fun ω => stopValue z fun t => B t ω) = ENNReal.ofReal (atomMass z) • Measure.dirac c := by
    have h4 : (P.restrict {ω | (stopValue z fun t => B t ω) = c}).map
        (fun ω => stopValue z fun t => B t ω) =
          (P.restrict {ω | (stopValue z fun t => B t ω) = c}).map fun _ => c :=
      Measure.map_congr ((ae_restrict_iff' (hm (measurableSet_singleton c))).2
        (ae_of_all _ fun ω hω => hω))
    rw [h4, Measure.map_const, Measure.restrict_apply_univ, ← hc, ofReal_measureReal]
  have h5 : P.real {ω | ∃ u ≤ 1, |B u ω| = z} / 2 = atomMass z := by
    rw [hB.real_hit_eq hz, atomMass]
  have h6 := hB.real_stopValue_eq hz
  have h7 : P.map (fun ω => stopValue z fun t => B t ω) =
      (P.restrict {ω | ∀ u ≤ 1, |B u ω| < z}).map (fun ω => stopValue z fun t => B t ω) +
        (P.restrict {ω | ∀ u ≤ 1, |B u ω| < z}ᶜ).map (fun ω => stopValue z fun t => B t ω) := by
    rw [← Measure.map_add _ _ hm, Measure.restrict_add_restrict_compl hS]
  rw [stopLaw, h7, h1, hB.surviveLaw_eq hz, h2,
    Measure.restrict_union hd (hm (measurableSet_singleton z)), Measure.map_add _ _ hm,
    h3 _ (h6.2.trans h5), h3 _ (h6.1.trans h5), exitMeasure]

end Atoms

end CovarianceLoss.GaussianInterval
