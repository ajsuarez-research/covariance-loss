import CovarianceLoss.DirectPosterior.Determining
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric





















namespace CovarianceLoss.DirectPosterior

open MeasureTheory Filter Topology TopologicalSpace Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal BoundedContinuousFunction

section Embedding

variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E] [HasOuterApproxClosed E]
  [MeasurableSpace E] [BorelSpace E]

 
theorem tendsto_iff_lintegral_testFun {μ : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E} :
    Tendsto μ atTop (𝓝 p) ↔ ∀ z : TestIndex E,
      Tendsto (fun k => ∫⁻ x, testFun z x ∂(μ k : Measure E)) atTop
        (𝓝 (∫⁻ x, testFun z x ∂(p : Measure E))) := by
  refine ⟨fun h z => ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
    (testFun z)).tendsto p).comp h, fun h => weak_iff_basisUnion.2 fun F => ?_⟩
  have hF := isClosed_compl_basisUnion F
  have hU : MeasurableSet (basisUnion F) := (isOpen_basisUnion F).measurableSet
  have h1 (n k : ℕ) : 1 - ∫⁻ x, testFun (F, n) x ∂(μ k : Measure E) ≤
      (μ k : Measure E) (basisUnion F) := by
    refine tsub_le_iff_right.2 ?_
    rw [← prob_add_prob_compl (μ := (μ k : Measure E)) hU]
    exact add_le_add le_rfl (HasOuterApproxClosed.measure_le_lintegral hF _ n)
  have h2 (n : ℕ) : 1 - ∫⁻ x, testFun (F, n) x ∂(p : Measure E) ≤
      liminf (fun k => (μ k : Measure E) (basisUnion F)) atTop := by
    have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) (h (F, n))
      (Or.inl ENNReal.one_ne_top)
    rw [← h3.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall (h1 n))
  have h4 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (p : Measure E))
    (Or.inl ENNReal.one_ne_top)
  rw [← prob_compl_eq_one_sub hU.compl, compl_compl] at h4
  exact le_of_tendsto' h4 h2

 
noncomputable def testIntegral (p : ProbabilityMeasure E) (z : TestIndex E) : ℝ≥0∞ :=
  ∫⁻ x, testFun z x ∂(p : Measure E)

theorem measurable_testIntegral : Measurable (testIntegral (E := E)) :=
  measurable_pi_iff.2 fun z => (Measure.measurable_lintegral
    (testFun z).continuous.measurable.coe_nnreal_ennreal).comp measurable_subtypeVal

 
theorem isInducing_testIntegral : IsInducing (testIntegral (E := E)) := by
  have hc : Continuous (testIntegral (E := E)) := continuous_pi fun z =>
    ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (testFun z)
  refine isInducing_iff_nhds.2 fun p => le_antisymm (hc.tendsto p).le_comap ?_
  have h1 : Tendsto id (comap testIntegral (𝓝 (testIntegral p))) (𝓝 p) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    rw [tendsto_comap_iff] at hu
    exact tendsto_iff_lintegral_testFun.2 fun z => tendsto_pi_nhds.1 hu z
  exact h1

theorem secondCountableTopology_probabilityMeasure :
    SecondCountableTopology (ProbabilityMeasure E) :=
  isInducing_testIntegral.secondCountableTopology

 
theorem borelSpace_probabilityMeasure : BorelSpace (ProbabilityMeasure E) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · have h1 : Measurable[borel (ProbabilityMeasure E)]
        (fun p : ProbabilityMeasure E => (p : Measure E)) := by
      refine @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure _ _
        (borel (ProbabilityMeasure E)) _ _ (fun p => inferInstance) {C : Set E | IsClosed C}
        ?_ isPiSystem_isClosed fun C hC => ?_
      · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
      · let : MeasurableSpace (ProbabilityMeasure E) := borel _
        have : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
        exact measurable_of_tendsto_metrizable (fun n =>
          (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
            (IsClosed.apprSeq hC n)).measurable) (tendsto_pi_nhds.2 fun p =>
              HasOuterApproxClosed.tendsto_lintegral_apprSeq hC (p : Measure E))
    exact h1.comap_le
  · refine MeasurableSpace.generateFrom_le fun U hU => ?_
    obtain ⟨V, hV, rfl⟩ := isInducing_testIntegral.isOpen_iff.1 hU
    exact measurable_testIntegral hV.measurableSet

end Embedding

section Complete

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {u : ℕ → LevyProkhorov (ProbabilityMeasure E)}



theorem exists_finite_closedBalls (hu : CauchySeq u) {e : ℝ≥0∞} (he : 0 < e) (he' : e ≠ ∞) :
    ∃ F : Set E, F.Finite ∧ ∀ k, ((u k).toMeasure : Measure E)
      (⋃ x ∈ F, Metric.closedBall x (2 * e.toReal))ᶜ ≤ 2 * e := by
  have hr : 0 < e.toReal := ENNReal.toReal_pos he.ne' he'
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu e.toReal hr
  have h1 (i : ℕ) : ∃ K : Set E, IsCompact K ∧ ((u i).toMeasure : Measure E) Kᶜ ≤ e := by
    obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := ((u i).toMeasure : Measure E))) e he
    exact ⟨K, hK, h _ rfl⟩
  choose K hK hKe using h1
  set A : Set E := ⋃ i ∈ Finset.range (N + 1), K i with hA
  have hAc : IsCompact A := (Finset.range (N + 1)).isCompact_biUnion fun i _ => hK i
  have hAe (i : ℕ) (hi : i ≤ N) : ((u i).toMeasure : Measure E) Aᶜ ≤ e := by
    refine (measure_mono (compl_subset_compl.2 ?_)).trans (hKe i)
    exact subset_biUnion_of_mem (u := K) (Finset.mem_coe.2 (Finset.mem_range.2
      (Nat.lt_succ_of_le hi)))
  obtain ⟨F, -, hF, hcov⟩ := hAc.finite_cover_balls hr
  refine ⟨F, hF, fun k => ?_⟩
  set C : Set E := ⋃ x ∈ F, Metric.closedBall x (2 * e.toReal) with hC
  have hCm : MeasurableSet C :=
    (hF.isClosed_biUnion fun x _ => Metric.isClosed_closedBall).measurableSet
  have h2 : Metric.thickening e.toReal A ⊆ C := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    refine mem_iUnion₂.2 ⟨x, hx, Metric.mem_closedBall.2 ?_⟩
    have h3 := dist_triangle y z x
    have h4 := Metric.mem_ball.1 hzx
    linarith
  rcases le_total k N with hk | hk
  · refine (measure_mono (compl_subset_compl.2
      ((Metric.self_subset_thickening hr A).trans h2))).trans ((hAe k hk).trans ?_)
    rw [two_mul]
    exact le_self_add
  · have h5 : levyProkhorovEDist ((u k).toMeasure : Measure E) ((u N).toMeasure : Measure E) <
        e := by
      have h6 := edist_lt_ofReal.2 (hN k hk)
      rwa [ENNReal.ofReal_toReal he'] at h6
    have h7 := right_measure_le_of_levyProkhorovEDist_lt h5 hAc.measurableSet
    rw [prob_compl_eq_one_sub hCm]
    refine tsub_le_iff_left.2 ?_
    calc (1 : ℝ≥0∞) = ((u N).toMeasure : Measure E) A + ((u N).toMeasure : Measure E) Aᶜ :=
          (prob_add_prob_compl hAc.measurableSet).symm
      _ ≤ (((u k).toMeasure : Measure E) C + e) + e :=
          add_le_add (h7.trans (add_le_add (measure_mono h2) le_rfl)) (hAe N le_rfl)
      _ = ((u k).toMeasure : Measure E) C + 2 * e := by rw [two_mul, add_assoc]

 
theorem isTight_of_cauchySeq (hu : CauchySeq u) :
    IsTightMeasureSet (range fun k => ((u k).toMeasure : Measure E)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  set e : ℕ → ℝ≥0∞ := fun m => min (δ m / 2) (2⁻¹ ^ m) with he
  have h2 (m : ℕ) : (2⁻¹ : ℝ≥0∞) ^ m ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have he0 (m : ℕ) : 0 < e m :=
    lt_min (ENNReal.div_pos (hδ0 m).ne' ENNReal.ofNat_ne_top) (ENNReal.pow_pos (by norm_num) _)
  have he1 (m : ℕ) : e m ≠ ∞ := ne_top_of_le_ne_top (h2 m) (min_le_right _ _)
  choose F hF hFe using fun m => exists_finite_closedBalls hu (he0 m) (he1 m)
  set C : ℕ → Set E := fun m => ⋃ x ∈ F m, Metric.closedBall x (2 * (e m).toReal) with hC
  have hCc (m : ℕ) : IsClosed (C m) :=
    (hF m).isClosed_biUnion fun x _ => Metric.isClosed_closedBall
  refine ⟨⋂ m, C m, ?_, ?_⟩
  · refine TotallyBounded.isCompact_of_isClosed (Metric.totallyBounded_iff.2 fun η hη => ?_)
      (isClosed_iInter hCc)
    have h3 : Tendsto (fun m : ℕ => 2 * (2⁻¹ : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
        (by norm_num)).const_mul 2
    obtain ⟨m, hm⟩ := (h3.eventually (gt_mem_nhds hη)).exists
    refine ⟨F m, hF m, (iInter_subset C m).trans
      (iUnion₂_mono fun x _ => Metric.closedBall_subset_ball (lt_of_le_of_lt ?_ hm))⟩
    have h4 : (e m).toReal ≤ (2⁻¹ : ℝ) ^ m := by
      have h5 := ENNReal.toReal_mono (h2 m) (min_le_right (δ m / 2) (2⁻¹ ^ m))
      simpa using h5
    linarith
  · rintro _ ⟨k, rfl⟩
    rw [compl_iInter]
    refine (measure_iUnion_le _).trans ((tsum_le_tsum fun m => ?_).trans hδ.le)
    refine (hFe m k).trans ?_
    calc 2 * e m ≤ 2 * (δ m / 2) := mul_le_mul_right (min_le_left _ _) 2
      _ = δ m := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

 
theorem completeSpace_levyProkhorov : CompleteSpace (LevyProkhorov (ProbabilityMeasure E)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : IsCompact (closure (range fun k => (u k).toMeasure)) := by
    refine isCompact_closure_of_isTightMeasureSet ((isTight_of_cauchySeq hu).subset ?_)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨p, -, φ, hφ, hp⟩ := h1.tendsto_subseq (x := fun k => (u k).toMeasure)
    fun k => subset_closure ⟨k, rfl⟩
  refine ⟨.ofMeasure p, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  exact (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto p).comp hp

end Complete

section Polish

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

 
theorem polishSpace_probabilityMeasure : PolishSpace (ProbabilityMeasure E) := by
  let := upgradeIsCompletelyMetrizable E
  have h1 : CompleteSpace (LevyProkhorov (ProbabilityMeasure E)) := completeSpace_levyProkhorov
  have h2 : SecondCountableTopology (ProbabilityMeasure E) :=
    secondCountableTopology_probabilityMeasure
  have h3 : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure E)) :=
    LevyProkhorov.probabilityMeasureHomeomorph.symm.isInducing.secondCountableTopology
  exact LevyProkhorov.probabilityMeasureHomeomorph.isClosedEmbedding.polishSpace

 
theorem measurableSet_empirical_converges :
    MeasurableSet {y : ℕ → E | ∃ p, Tendsto (fun k => empiricalProbability k y) atTop (𝓝 p)} := by
  have := polishSpace_probabilityMeasure (E := E)
  have := borelSpace_probabilityMeasure (E := E)
  exact measurableSet_exists_tendsto fun k => measurable_empiricalProbability k



theorem measurable_occupationLimit_of_cauchy (p₀ : ProbabilityMeasure E) :
    Measurable (occupationLimit p₀) := by
  classical
  have := borelSpace_probabilityMeasure (E := E)
  obtain ⟨C, hC⟩ : ∃ C : Set (ℕ → E),
      C = {y | ∃ p, Tendsto (fun k => empiricalProbability k y) atTop (𝓝 p)} := ⟨_, rfl⟩
  have hCm : MeasurableSet C := hC ▸ measurableSet_empirical_converges
  have h1 (k : ℕ) : Measurable (C.piecewise (empiricalProbability k) fun _ => p₀) :=
    (measurable_empiricalProbability k).piecewise hCm measurable_const
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun y => ?_)
  by_cases hy : y ∈ C
  · obtain ⟨p, hp⟩ : ∃ p, Tendsto (fun k => empiricalProbability k y) atTop (𝓝 p) := by
      rwa [hC] at hy
    rw [occupationLimit_eq p₀ hp]
    exact hp.congr fun k => (Set.piecewise_eq_of_mem _ _ _ hy).symm
  · have hy' : ¬∃ p, Tendsto (fun k => empiricalProbability k y) atTop (𝓝 p) := by
      rwa [hC] at hy
    rw [occupationLimit_default p₀ hy']
    exact tendsto_const_nhds.congr fun k =>
      (Set.piecewise_eq_of_notMem C (empiricalProbability k) (fun _ => p₀) hy).symm

end Polish

end CovarianceLoss.DirectPosterior
