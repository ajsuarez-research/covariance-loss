import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Basic




















namespace CovarianceLoss.SeriesAtoms

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}

section Events

variable [MeasurableSpace H] {X : ℕ → Ω → H}

 
abbrev eventsOf (X : ℕ → Ω → H) (I : Set ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ I, MeasurableSpace.comap (X i) inferInstance

theorem measurable_eventsOf {I : Set ℕ} {i : ℕ} (hi : i ∈ I) : Measurable[eventsOf X I] (X i) :=
  (comap_measurable (X i)).mono (le_iSup₂_of_le i hi le_rfl) le_rfl

theorem eventsOf_le (hm : ∀ i, Measurable (X i)) (I : Set ℕ) : eventsOf X I ≤ m₀ :=
  iSup₂_le fun i _ => (hm i).comap_le

theorem eventsOf_mono {I J : Set ℕ} (h : I ⊆ J) : eventsOf X I ≤ eventsOf X J :=
  biSup_mono fun _ hi => h hi

theorem indep_eventsOf (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) {I J : Set ℕ}
    (h : Disjoint I J) : Indep (eventsOf X I) (eventsOf X J) μ :=
  indep_iSup_of_disjoint (fun i => (hm i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hX) h

theorem indepFun_of_eventsOf (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) {I J : Set ℕ}
    (h : Disjoint I J) {U V : Ω → H} (hU : Measurable[eventsOf X I] U)
    (hV : Measurable[eventsOf X J] V) : IndepFun U V μ :=
  (IndepFun_iff_Indep U V μ).2 (indep_of_indep_of_le_left
    (indep_of_indep_of_le_right (indep_eventsOf hm hX h) hV.comap_le) hU.comap_le)

end Events

variable [NormedAddCommGroup H] {X : ℕ → Ω → H} {S : Ω → H}

 
noncomputable def tailSum (X : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  limUnder atTop fun m => ∑ i ∈ Ico n m, X i ω

section Pointwise

variable {ω : Ω} {s : H}

theorem tailSum_eq (h : Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 s)) (n : ℕ) :
    tailSum X n ω = s - ∑ i ∈ range n, X i ω := by
  refine Tendsto.limUnder_eq ((h.sub_const _).congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [sum_Ico_eq_sub _ hm]

theorem tailSum_zero (h : Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 s)) :
    tailSum X 0 ω = s := by
  rw [tailSum_eq h, range_zero, sum_empty, sub_zero]

theorem sum_add_tailSum (h : Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 s)) (n : ℕ) :
    ∑ i ∈ range n, X i ω + tailSum X n ω = s := by
  rw [tailSum_eq h, add_sub_cancel]

theorem tailSum_succ (h : Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 s)) (n : ℕ) :
    tailSum X n ω = X n ω + tailSum X (n + 1) ω := by
  rw [tailSum_eq h, tailSum_eq h, sum_range_succ]
  abel

theorem tendsto_tailSum (h : Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 s)) :
    Tendsto (fun n => tailSum X n ω) atTop (𝓝 0) := by
  have h1 := h.const_sub s
  rw [sub_self] at h1
  exact h1.congr fun n => (tailSum_eq h n).symm



theorem tailSum_eq_of_forall
    (h : Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 s)) {t : ℕ → H} {N K : ℕ} (hK : N ≤ K)
    (hb : ∀ i ∈ Ico N K, X i ω = t i - t (i + 1)) (hN : tailSum X N ω = t N) :
    tailSum X K ω = t K := by
  induction K, hK using Nat.le_induction with
  | base => exact hN
  | succ K hK ih =>
    have h1 := ih fun i hi =>
      hb i (mem_Ico.2 ⟨(mem_Ico.1 hi).1, (mem_Ico.1 hi).2.trans K.lt_succ_self⟩)
    have h2 := tailSum_succ h K
    rw [h1, hb K (mem_Ico.2 ⟨hK, K.lt_succ_self⟩)] at h2
    rw [eq_sub_of_add_eq' h2.symm, sub_sub_cancel]

end Pointwise

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]



theorem measure_add_eq_le [IsFiniteMeasure μ] {U V : Ω → H} (hUV : IndepFun U V μ)
    (hU : Measurable U) (hV : Measurable V) {A : Set H} (hA : MeasurableSet A) {M : ℝ≥0∞}
    (hM : ∀ x, μ {ω | V ω = x} ≤ M) (s : H) :
    μ {ω | U ω ∈ A ∧ U ω + V ω = s} ≤ M * μ {ω | U ω ∈ A} := by
  have hD : MeasurableSet {z : H × H | z.1 ∈ A ∧ z.1 + z.2 = s} :=
    (measurable_fst hA).inter (measurableSet_eq_fun (measurable_fst.add measurable_snd)
      measurable_const)
  have h1 : μ {ω | U ω ∈ A ∧ U ω + V ω = s} =
      ((μ.map U).prod (μ.map V)) {z : H × H | z.1 ∈ A ∧ z.1 + z.2 = s} := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hUV,
      Measure.map_apply (hU.prodMk hV) hD]
    rfl
  have h2 (x : H) : (μ.map V) (Prod.mk x ⁻¹' {z : H × H | z.1 ∈ A ∧ z.1 + z.2 = s}) ≤
      A.indicator (fun _ => M) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Measure.map_apply hV (measurable_prodMk_left hD)]
      refine (measure_mono fun ω hω => ?_).trans (hM (s - x))
      exact eq_sub_of_add_eq' hω.2
    · have h3 : Prod.mk x ⁻¹' {z : H × H | z.1 ∈ A ∧ z.1 + z.2 = s} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hx hy.1
      rw [h3, measure_empty]
      exact zero_le
  rw [h1, Measure.prod_apply hD]
  refine (lintegral_mono h2).trans (le_of_eq ?_)
  rw [lintegral_indicator_const hA, Measure.map_apply hU hA]
  rfl

theorem measurable_partialSum (X : ℕ → Ω → H) (n : ℕ) :
    Measurable[eventsOf X (Set.Iio n)] fun ω => ∑ i ∈ range n, X i ω := by
  let _ : MeasurableSpace Ω := eventsOf X (Set.Iio n)
  exact Finset.measurable_fun_sum _ fun i hi =>
    measurable_eventsOf (Set.mem_Iio.2 (mem_range.1 hi))



theorem exists_modification (hP : IsProbabilityMeasure μ) (hm : ∀ i, Measurable (X i)) {x : ℕ → H}
    (hx : ∀ i, μ {ω | X i ω = x i} ≠ 0) {b : ℕ → H} (hb : ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞) :
    ∃ b' : ℕ → H, (∀ i, μ {ω | X i ω = b' i} ≠ 0) ∧ ∑' i, μ {ω | X i ω ≠ b' i} ≠ ∞ := by
  classical
  refine ⟨fun i => if μ {ω | X i ω = b i} = 0 then x i else b i, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hx i
    · exact h
  · refine ne_top_of_le_ne_top hb (tsum_le_tsum fun i => ?_)
    dsimp only
    split_ifs with h
    · have h1 : μ {ω | X i ω ≠ b i} = 1 := by
        have h2 := prob_compl_eq_one_sub (μ := μ) (hm i (measurableSet_singleton (b i)))
        rwa [show μ (X i ⁻¹' {b i}) = 0 from h, tsub_zero] at h2
      rw [h1]
      exact prob_le_one
    · exact le_rfl

variable [CompleteSpace H]

theorem measurable_tailSum (X : ℕ → Ω → H) (n : ℕ) :
    Measurable[eventsOf X (Set.Ici n)] (tailSum X n) := by
  let _ : MeasurableSpace Ω := eventsOf X (Set.Ici n)
  refine (StronglyMeasurable.limUnder fun m => ?_).measurable
  exact (Finset.measurable_fun_sum _ fun i hi =>
    measurable_eventsOf (Set.mem_Ici.2 (mem_Ico.1 hi).1)).stronglyMeasurable



theorem eventually_exists_tail_atom (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {s : H}
    (hs : μ {ω | S ω = s} ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ x, 1 - δ < μ.real {ω | tailSum X n ω = x} := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hT (n : ℕ) : Measurable (tailSum X n) :=
    (measurable_tailSum X n).mono (eventsOf_le hm _) le_rfl
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  set α := μ.real {ω | tailSum X 0 ω = s} with hα
  have hα0 : 0 < α := by
    refine ENNReal.toReal_pos (fun h => hs ?_) (measure_ne_top _ _)
    rw [measure_eq_zero_iff_ae_notMem] at h ⊢
    filter_upwards [h, hS] with ω h1 h2 h3
    exact h1 ((tailSum_zero h2).trans h3)
  set ε := α * d / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨l, hl0, hl⟩ : ∃ l, 0 < l ∧ μ.real {ω | ‖tailSum X 0 ω - s‖ ≤ 2 * l} < α + ε := by
    have h1 := tendsto_measure_cthickening_of_isClosed (μ := μ.map (tailSum X 0)) (s := {s})
      ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
    have h2 : (μ.map (tailSum X 0)) {s} < ENNReal.ofReal (α + ε) := by
      rw [Measure.map_apply (hT 0) (measurableSet_singleton s),
        ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)]
      change α < α + ε
      linarith
    obtain ⟨r, hr, hr0⟩ := (((h1.eventually_lt_const h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hr0' : 0 < r := hr0
    refine ⟨r / 2, half_pos hr0', ?_⟩
    rw [Metric.cthickening_singleton _ hr0'.le, Measure.map_apply (hT 0)
      Metric.isClosed_closedBall.measurableSet,
      ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)] at hr
    refine lt_of_eq_of_lt ?_ hr
    rw [measureReal_def, mul_div_cancel₀ r two_ne_zero]
    congr 2
    ext ω
    exact mem_closedBall_iff_norm.symm
  have h3 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae (μ := μ)
    (f := fun n => tailSum X n) (g := fun _ => 0) (fun n => (hT n).aestronglyMeasurable)
    (by filter_upwards [hS] with ω h using tendsto_tailSum h)) l hl0
  filter_upwards [h3.eventually_lt_const (ENNReal.ofReal_pos.2 hε0)] with n hn
  simp only [sub_zero] at hn
  have hn' : μ.real {ω | l ≤ ‖tailSum X n ω‖} < ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn
  by_contra! hcon
  have hdδ : 1 - δ ≤ 1 - d := by linarith [min_le_left δ 1]
  set U : Ω → H := fun ω => ∑ i ∈ range n, X i ω with hU
  have hUm : Measurable[eventsOf X (Set.Iio n)] U := measurable_partialSum X n
  have hI : IndepFun U (tailSum X n) μ := indepFun_of_eventsOf hm hX
    (Set.disjoint_left.2 fun i hi hi' => absurd (Set.mem_Iio.1 hi) (not_lt.2 hi')) hUm
    (measurable_tailSum X n)
  have h4 := measure_add_eq_le hI (hUm.mono (eventsOf_le hm _) le_rfl) (hT n)
    (A := Metric.closedBall s l) Metric.isClosed_closedBall.measurableSet
    (M := ENNReal.ofReal (1 - d)) (fun x => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (by linarith)).2 ((hcon x).trans hdδ)) s
  have h5 : μ.real {ω | U ω ∈ Metric.closedBall s l ∧ U ω + tailSum X n ω = s} ≤
      (1 - d) * μ.real {ω | U ω ∈ Metric.closedBall s l} := by
    have h6 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h6
  have h6 : α ≤ μ.real {ω | l ≤ ‖tailSum X n ω‖} +
      μ.real {ω | U ω ∈ Metric.closedBall s l ∧ U ω + tailSum X n ω = s} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hS] with ω h7 h8
    have h9 : S ω = s := (tailSum_zero h7).symm.trans h8
    have h10 : U ω + tailSum X n ω = s := (sum_add_tailSum h7 n).trans h9
    rcases le_or_gt l ‖tailSum X n ω‖ with h11 | h11
    · exact Or.inl h11
    · refine Or.inr ⟨?_, h10⟩
      rw [mem_closedBall_iff_norm, ← h10, sub_add_cancel_left, norm_neg]
      exact h11.le
  have h7 : μ.real {ω | U ω ∈ Metric.closedBall s l} ≤ μ.real {ω | l ≤ ‖tailSum X n ω‖} +
      μ.real {ω | ‖tailSum X 0 ω - s‖ ≤ 2 * l} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hS] with ω h8 h9
    rcases le_or_gt l ‖tailSum X n ω‖ with h11 | h11
    · exact Or.inl h11
    · refine Or.inr ?_
      have h12 : tailSum X 0 ω - s = (U ω - s) + tailSum X n ω := by
        rw [tailSum_zero h8, ← sum_add_tailSum h8 n]
        abel
      have h13 : ‖U ω - s‖ ≤ l := mem_closedBall_iff_norm.1 h9
      change ‖tailSum X 0 ω - s‖ ≤ 2 * l
      rw [h12]
      linarith [norm_add_le (U ω - s) (tailSum X n ω)]
  have h8 : (1 - d) * μ.real {ω | U ω ∈ Metric.closedBall s l} ≤ (1 - d) * (α + 2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h9 : 0 < d * ε := by positivity
  nlinarith

theorem measurableSet_exists_ne (X : ℕ → Ω → H) (b : ℕ → H) (N K : ℕ) :
    MeasurableSet[eventsOf X (Set.Iio K)] {ω | ∃ i ∈ Ico N K, X i ω ≠ b i} := by
  have h1 : {ω | ∃ i ∈ Ico N K, X i ω ≠ b i} = ⋃ i ∈ Ico N K, {ω | X i ω ≠ b i} := by
    ext ω
    simp
  rw [h1]
  let _ : MeasurableSpace Ω := eventsOf X (Set.Iio K)
  exact Finset.measurableSet_biUnion _ fun i hi =>
    measurable_eventsOf (Set.mem_Iio.2 (mem_Ico.1 hi).2) (measurableSet_singleton (b i)).compl




theorem mul_measureReal_exists_ne_le (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {t : ℕ → H} {N : ℕ}
    {p : ℝ} (ht : ∀ n, N ≤ n → p ≤ μ.real {ω | tailSum X n ω = t n}) {K : ℕ} (hK : N ≤ K) :
    p * μ.real {ω | ∃ i ∈ Ico N K, X i ω ≠ t i - t (i + 1)} ≤
      μ.real ({ω | tailSum X N ω ≠ t N} ∩ {ω | ∃ i ∈ Ico N K, X i ω ≠ t i - t (i + 1)}) := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    set U : ℕ → Set Ω := fun K => {ω | ∃ i ∈ Ico N K, X i ω ≠ t i - t (i + 1)} with hU
    have hUm (K : ℕ) : MeasurableSet (U K) :=
      eventsOf_le hm _ _ (measurableSet_exists_ne X (fun i => t i - t (i + 1)) N K)
    have hsub : U K ⊆ U (K + 1) := fun ω ⟨i, hi, h⟩ =>
      ⟨i, mem_Ico.2 ⟨(mem_Ico.1 hi).1, (mem_Ico.1 hi).2.trans K.lt_succ_self⟩, h⟩
    have h1 : p * μ.real (U (K + 1) \ U K) ≤
        μ.real ({ω | tailSum X N ω ≠ t N} ∩ (U (K + 1) \ U K)) := by
      have h2 : μ ((U (K + 1) \ U K) ∩ {ω | tailSum X (K + 1) ω = t (K + 1)}) =
          μ (U (K + 1) \ U K) * μ {ω | tailSum X (K + 1) ω = t (K + 1)} := by
        refine (Indep_iff _ _ μ).1 (indep_eventsOf hm hX (I := Set.Iio (K + 1))
          (J := Set.Ici (K + 1)) (Set.disjoint_left.2 fun i hi hi' =>
            absurd (Set.mem_Iio.1 hi) (not_lt.2 hi'))) _ _ ?_
          (measurable_tailSum X (K + 1) (measurableSet_singleton _))
        refine MeasurableSet.diff (measurableSet_exists_ne X _ N (K + 1)) ?_
        exact eventsOf_mono (Set.Iio_subset_Iio K.le_succ) _ (measurableSet_exists_ne X _ N K)
      have h3 : μ.real (U (K + 1) \ U K) * μ.real {ω | tailSum X (K + 1) ω = t (K + 1)} ≤
          μ.real ({ω | tailSum X N ω ≠ t N} ∩ (U (K + 1) \ U K)) := by
        rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← h2]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hS] with ω h4 h5
        obtain ⟨⟨h6, h7⟩, h8⟩ := h5
        refine ⟨fun h9 => ?_, h6, h7⟩
        have h10 : ∀ i ∈ Ico N K, X i ω = t i - t (i + 1) := by
          by_contra! h
          exact h7 h
        obtain ⟨i, hi, hne⟩ := h6
        rcases (Nat.lt_succ_iff_lt_or_eq.1 (mem_Ico.1 hi).2) with h11 | rfl
        · exact hne (h10 i (mem_Ico.2 ⟨(mem_Ico.1 hi).1, h11⟩))
        · refine hne ?_
          have h12 := tailSum_succ h4 i
          have h13 : tailSum X (i + 1) ω = t (i + 1) := h8
          rw [tailSum_eq_of_forall h4 hK h10 h9, h13] at h12
          exact eq_sub_of_add_eq h12.symm
      refine le_trans ?_ h3
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (ht _ (hK.trans K.le_succ)) measureReal_nonneg
    have h2 : μ.real (U (K + 1)) = μ.real (U K) + μ.real (U (K + 1) \ U K) := by
      have h4 := measureReal_inter_add_sdiff (μ := μ) (s := U (K + 1)) (hUm K)
      rw [Set.inter_eq_self_of_subset_right hsub] at h4
      exact h4.symm
    have h3 : μ.real ({ω | tailSum X N ω ≠ t N} ∩ U (K + 1)) =
        μ.real ({ω | tailSum X N ω ≠ t N} ∩ U K) +
          μ.real ({ω | tailSum X N ω ≠ t N} ∩ (U (K + 1) \ U K)) := by
      have h4 := measureReal_inter_add_sdiff (μ := μ) (s := {ω | tailSum X N ω ≠ t N} ∩ U (K + 1))
        (hUm K)
      rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hsub, Set.inter_sdiff_assoc] at h4
      exact h4.symm
    change p * μ.real (U (K + 1)) ≤ μ.real ({ω | tailSum X N ω ≠ t N} ∩ U (K + 1))
    rw [h2, h3, mul_add]
    exact add_le_add ih h1

theorem iIndepSet_ne (hX : iIndepFun X μ) (b : ℕ → H) : iIndepSet (fun i => {ω | X i ω ≠ b i}) μ :=
  (iIndepSet_iff_iIndep _ _).2 (iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).1 hX) fun i =>
    MeasurableSpace.generateFrom_le (by
      rintro _ rfl
      exact ⟨{b i}ᶜ, (measurableSet_singleton (b i)).compl, rfl⟩))

 
theorem exists_tsum_ne_top (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {s : H}
    (hs : μ {ω | S ω = s} ≠ 0) : ∃ b : ℕ → H, ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞ := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_exists_tail_atom hm hX hS hs (δ := 1 / 4) (by norm_num))
  choose! t ht using hN
  refine ⟨fun i => t i - t (i + 1), fun htop => ?_⟩
  set U : ℕ → Set Ω := fun K => {ω | ∃ i ∈ Ico N (N + K), X i ω ≠ t i - t (i + 1)} with hU
  have h1 := measure_limsup_eq_one (fun i => hm i (measurableSet_singleton (t i - t (i + 1))).compl)
    (iIndepSet_ne hX fun i => t i - t (i + 1)) htop
  have h2 (K : ℕ) : μ (U K) ≤ ENNReal.ofReal (1 / 3) := by
    have h3 := mul_measureReal_exists_ne_le hm hX hS (t := t) (p := 3 / 4)
      (fun n hn => by linarith [ht n hn]) (Nat.le_add_right N K)
    have h4 : μ.real {ω | tailSum X N ω ≠ t N} = 1 - μ.real {ω | tailSum X N ω = t N} :=
      probReal_compl_eq_one_sub
        ((measurable_tailSum X N).mono (eventsOf_le hm _) le_rfl (measurableSet_singleton _))
    have h5 := h3.trans (measureReal_mono Set.inter_subset_left)
    rw [h4] at h5
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)]
    change μ.real (U K) ≤ 1 / 3
    linarith [ht N le_rfl]
  have h3 : limsup (fun i => {ω | X i ω ≠ t i - t (i + 1)}) atTop ⊆ ⋃ K, U K := by
    intro ω hω
    obtain ⟨i, hi, h4⟩ := frequently_atTop.1 (mem_limsup_iff_frequently_mem.1 hω) N
    exact Set.mem_iUnion.2 ⟨i + 1, i, mem_Ico.2 ⟨hi, by omega⟩, h4⟩
  have hmono : Monotone U := fun K L hKL ω ⟨i, hi, h⟩ =>
    ⟨i, mem_Ico.2 ⟨(mem_Ico.1 hi).1, (mem_Ico.1 hi).2.trans_le (by omega)⟩, h⟩
  have h4 : μ (⋃ K, U K) ≤ ENNReal.ofReal (1 / 3) := by
    rw [hmono.measure_iUnion]
    exact iSup_le h2
  have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 3) := h1.symm.le.trans ((measure_mono h3).trans h4)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
  norm_num at h5

 
theorem exists_summand_atom (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {s : H}
    (hs : μ {ω | S ω = s} ≠ 0) (i : ℕ) : ∃ x, μ {ω | X i ω = x} ≠ 0 := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  by_contra! hcon
  have hU : Measurable[eventsOf X {i}ᶜ] fun ω => ∑ j ∈ range i, X j ω + tailSum X (i + 1) ω := by
    refine Measurable.add ((measurable_partialSum X i).mono (eventsOf_mono fun j hj => ?_) le_rfl)
      ((measurable_tailSum X (i + 1)).mono (eventsOf_mono fun j hj => ?_) le_rfl)
    · exact (Set.mem_Iio.1 hj).ne
    · exact (Nat.lt_of_succ_le (Set.mem_Ici.1 hj)).ne'
  have h1 := measure_add_eq_le (indepFun_of_eventsOf hm hX (I := {i}ᶜ) (J := {i})
    disjoint_compl_left hU (measurable_eventsOf rfl)) (hU.mono (eventsOf_le hm _) le_rfl) (hm i)
    MeasurableSet.univ (M := 0) (fun x => (hcon x).le) s
  rw [zero_mul, nonpos_iff_eq_zero, measure_eq_zero_iff_ae_notMem] at h1
  refine hs (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h1, hS] with ω h2 h3 h4
  refine h2 ⟨Set.mem_univ _, ?_⟩
  have h5 : S ω = s := h4
  rw [← h5, ← sum_add_tailSum h3 i, tailSum_succ h3 i]
  abel

 
theorem exists_atom_of_tsum_ne_top (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {b : ℕ → H}
    (hb : ∀ i, μ {ω | X i ω = b i} ≠ 0) (hsum : ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞) :
    ∃ s, μ {ω | S ω = s} ≠ 0 := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_sum_nat_add _ hsum).eventually_lt_const one_pos).exists
  set A : Set Ω := ⋂ i ∈ range N, {ω | X i ω = b i} with hA
  set B : Set Ω := ⋂ i : ℕ, ⋂ _ : N ≤ i, {ω | X i ω = b i} with hB
  have hAm : MeasurableSet[eventsOf X (Set.Iio N)] A := by
    let _ : MeasurableSpace Ω := eventsOf X (Set.Iio N)
    exact Finset.measurableSet_biInter _ fun i hi =>
      measurable_eventsOf (Set.mem_Iio.2 (mem_range.1 hi)) (measurableSet_singleton (b i))
  have hBm : MeasurableSet[eventsOf X (Set.Ici N)] B := by
    let _ : MeasurableSpace Ω := eventsOf X (Set.Ici N)
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      measurable_eventsOf (Set.mem_Ici.2 hi) (measurableSet_singleton (b i))
  have h1 : μ A ≠ 0 := by
    change μ (⋂ i ∈ range N, X i ⁻¹' {b i}) ≠ 0
    rw [hX.meas_biInter fun i _ => ⟨{b i}, measurableSet_singleton (b i), rfl⟩]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have h2 : μ B ≠ 0 := by
    intro h3
    have h4 : μ Bᶜ = 1 := by
      rw [prob_compl_eq_one_sub (eventsOf_le hm _ _ hBm), h3, tsub_zero]
    have h5 : Bᶜ ⊆ ⋃ k, {ω | X (k + N) ω ≠ b (k + N)} := by
      intro ω hω
      simp only [hB, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hω
      obtain ⟨i, hi, hne⟩ := hω
      exact Set.mem_iUnion.2 ⟨i - N, by rwa [Set.mem_ofPred_eq, Nat.sub_add_cancel hi]⟩
    exact absurd ((measure_mono h5).trans (measure_iUnion_le _)) (not_le.2 (by rwa [h4]))
  have h3 : μ (A ∩ B) ≠ 0 := by
    rw [(Indep_iff _ _ μ).1 (indep_eventsOf hm hX (Set.disjoint_left.2 fun i hi hi' =>
      absurd (Set.mem_Iio.1 hi) (not_lt.2 hi'))) _ _ hAm hBm]
    exact mul_ne_zero h1 h2
  have h4 {ω : Ω} (hω : ω ∈ A ∩ B) (i : ℕ) : X i ω = b i := by
    rcases lt_or_ge i N with hi | hi
    · exact Set.mem_iInter₂.1 hω.1 i (mem_range.2 hi)
    · exact Set.mem_iInter₂.1 hω.2 i hi
  obtain ⟨ω₀, h5, h6⟩ := ((frequently_ae_mem_iff.2 h3).and_eventually hS).exists
  refine ⟨S ω₀, fun h7 => h3 (nonpos_iff_eq_zero.1 ((measure_mono_ae ?_).trans h7.le))⟩
  filter_upwards [hS] with ω h8 h9
  refine tendsto_nhds_unique h8 (h6.congr fun m => ?_)
  exact sum_congr rfl fun i _ => (h4 h5 i).trans (h4 h9 i).symm

 
theorem exists_atom_of_forall_exists (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {x : ℕ → H}
    (hx : ∀ i, μ {ω | X i ω = x i} ≠ 0) {b : ℕ → H} (hb : ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞) :
    ∃ s, μ {ω | S ω = s} ≠ 0 := by
  obtain ⟨b', hb', hsum⟩ := exists_modification hX.isProbabilityMeasure hm hx hb
  exact exists_atom_of_tsum_ne_top hm hX hS hb' hsum




theorem exists_atom_iff (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) :
    (∃ s, μ {ω | S ω = s} ≠ 0) ↔
      ∃ b : ℕ → H, (∀ i, μ {ω | X i ω = b i} ≠ 0) ∧ ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞ := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨b, hb, hsum⟩ => exists_atom_of_tsum_ne_top hm hX hS hb hsum⟩
  obtain ⟨b, hb⟩ := exists_tsum_ne_top hm hX hS hs
  choose x hx using exists_summand_atom hm hX hS hs
  exact exists_modification hX.isProbabilityMeasure hm hx hb




theorem measure_eq_zero_of_tsum_eq_top (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω)))
    (h : ∀ b : ℕ → H, ∑' i, μ {ω | X i ω ≠ b i} = ∞) (s : H) : μ {ω | S ω = s} = 0 := by
  by_contra hs
  obtain ⟨b, hb⟩ := exists_tsum_ne_top hm hX hS hs
  exact hb (h b)

end CovarianceLoss.SeriesAtoms
