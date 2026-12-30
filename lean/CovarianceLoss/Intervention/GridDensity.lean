import CovarianceLoss.Intervention.DensityConsistency
import CovarianceLoss.Intervention.DensityContinuation
import CovarianceLoss.Intervention.RefiningGrid
import CovarianceLoss.OccupationPosterior















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

section Cells

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]

omit [IsProbabilityMeasure Q₀] in
 
theorem setLIntegral_inv_cell_le {c : E → J} (hc : Measurable c) {D : Set E} {t : Finset J}
    (ht : ∀ y ∈ D, c y ∈ t) : ∫⁻ y in D, (Q₀ (c ⁻¹' {c y}))⁻¹ ∂Q₀ ≤ t.card := by
  rw [setLIntegral_comp_cell hc fun j => (Q₀ (c ⁻¹' {j}))⁻¹, tsum_eq_sum (s := t) fun j hj => ?_]
  · refine (sum_le_card_nsmul t _ 1 fun j _ => ?_).trans (by simp)
    exact (mul_le_mul_right (Measure.restrict_apply_le _ _) _).trans (ENNReal.inv_mul_le_one _)
  · have h1 : c ⁻¹' {j} ∩ D = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hj ?_
      rw [← show c y = j from hy.1]
      exact ht y hy.2
    rw [Measure.restrict_apply (hc (measurableSet_singleton j)), h1, measure_empty, mul_zero]

omit [IsProbabilityMeasure Q₀] in



theorem RefiningPartition.ae_summable_of_card (𝒜 : RefiningPartition Q₀ J) {a : ℝ} (ha : 0 < a)
    {D : ℕ → Set E} (hD : ⋃ m, D m = Set.univ) {t : ℕ → ℕ → Finset J}
    (ht : ∀ m i, ∀ y ∈ D m, 𝒜.index i y ∈ t m i)
    (hs : ∀ m, Summable fun i : ℕ => ((a + i + 1) ^ 2)⁻¹ * ((t m i).card : ℝ)) :
    ∀ᵐ y ∂Q₀, Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹ := by
  suffices h0 : ∀ m, ∀ᵐ y ∂Q₀.restrict (D m),
      Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹ by
    have h := (ae_restrict_iUnion_iff D _).2 h0
    rwa [hD, Measure.restrict_univ] at h
  intro m
  have hm (i : ℕ) : Measurable fun y => (Q₀ (𝒜.cell i y))⁻¹ :=
    (measurable_of_countable fun j => (Q₀ (𝒜.index i ⁻¹' {j}))⁻¹).comp (𝒜.charges i).measurable
  have h1 : ∫⁻ y in D m, ∑' i : ℕ, ENNReal.ofReal ((a + i + 1) ^ 2)⁻¹ * (Q₀ (𝒜.cell i y))⁻¹ ∂Q₀ ≠
      ∞ := by
    rw [lintegral_tsum fun i => ((hm i).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top (hs m).tsum_ofReal_ne_top (tsum_le_tsum fun i => ?_)
    rw [lintegral_const_mul _ (hm i), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (setLIntegral_inv_cell_le (𝒜.charges i).measurable (ht m i)) _
  have h2 := ae_lt_top (Measurable.tsum fun i => (hm i).const_mul _) h1
  filter_upwards [h2] with y hy
  refine (ENNReal.summable_toReal hy.ne).congr fun i => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv, mul_inv]
  rfl

end Cells



theorem measurableSpace_le_of_tendsto {α : Type*} [m₀ : MeasurableSpace α] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α] (m : MeasurableSpace α)
    {f : ℕ → α → α} (hf : ∀ i, @Measurable α α m m₀ (f i)) (h : Tendsto f atTop (𝓝 id)) :
    m₀ ≤ m := by
  have h1 : @Measurable α α m m₀ id :=
    @measurable_of_tendsto_metrizable α α m _ _ m₀ _ f id hf h
  exact fun s hs => h1 hs

section Dyadic

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}

 
theorem dyadicIndex_mem_Icc (j m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-(m : ℝ)) m) :
    dyadicIndex j y ∈ Finset.Icc (-((m : ℤ) * 2 ^ j)) ((m : ℤ) * 2 ^ j) := by
  have h : (0 : ℝ) < 2 ^ j := by positivity
  rw [Finset.mem_Icc, dyadicIndex, Int.le_floor]
  constructor
  · push_cast
    nlinarith [hy.1]
  · have h1 := Int.floor_le (2 ^ j * y)
    have h2 : ((⌊2 ^ j * y⌋ : ℤ) : ℝ) ≤ ((m * 2 ^ j : ℤ) : ℝ) := by
      push_cast
      nlinarith [hy.2]
    exact_mod_cast h2

 
theorem card_Icc_dyadic (j m : ℕ) :
    ((Finset.Icc (-((m : ℤ) * 2 ^ j)) ((m : ℤ) * 2 ^ j)).card : ℝ) ≤ (2 * m + 1) * 2 ^ j := by
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have h0 : (0 : ℤ) ≤ m * 2 ^ j := by positivity
  have h2 : (0 : ℤ) ≤ m * 2 ^ j + 1 - -(m * 2 ^ j) := by linarith
  have h3 : (((m * 2 ^ j + 1 - -(m * 2 ^ j) : ℤ).toNat : ℤ) : ℝ) =
      ((m * 2 ^ j + 1 - -(m * 2 ^ j) : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h2]
  rw [Int.card_Icc]
  rw [Int.cast_natCast] at h3
  rw [h3]
  push_cast
  linarith

omit [IsProbabilityMeasure Q₀] in


theorem ae_summable_dyadicGrid (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) :
    ∀ᵐ y ∂Q₀, Summable fun i : ℕ =>
      ((a + i + 1) ^ 2 * Q₀.real ((dyadicGrid hQ hJ).cell i y))⁻¹ := by
  refine (dyadicGrid hQ hJ).ae_summable_of_card ha (D := fun m => Set.Icc (-(m : ℝ)) m)
    (t := fun m i => Finset.Icc (-((m : ℤ) * 2 ^ J i)) ((m : ℤ) * 2 ^ J i)) ?_
    (fun m i y hy => dyadicIndex_mem_Icc (J i) m hy) fun m => ?_
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge |y|
    exact Set.mem_iUnion.2 ⟨m, abs_le.1 hm⟩
  · refine (hs.mul_left (2 * (m : ℝ) + 1)).of_nonneg_of_le (fun i => by positivity) fun i => ?_
    refine (mul_le_mul_of_nonneg_left (card_Icc_dyadic (J i) m) (by positivity)).trans_eq ?_
    rw [cellWidth, mul_inv, inv_inv]
    ring

theorem abs_dyadicIndex_mul_sub_le (j : ℕ) (y : ℝ) :
    |(dyadicIndex j y : ℝ) * (2 ^ j)⁻¹ - y| ≤ (2 ^ j)⁻¹ := by
  have h : (0 : ℝ) < 2 ^ j := by positivity
  have h1 := Int.floor_le (2 ^ j * y)
  have h2 := Int.lt_floor_add_one (2 ^ j * y)
  have h3 : (dyadicIndex j y : ℝ) * (2 ^ j)⁻¹ - y =
      ((dyadicIndex j y : ℝ) - 2 ^ j * y) * (2 ^ j)⁻¹ := by field_simp
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 h)]
  refine mul_le_of_le_one_left (inv_pos.2 h).le (abs_le.2 ⟨?_, ?_⟩)
  · rw [dyadicIndex]
    linarith
  · rw [dyadicIndex]
    linarith

theorem tendsto_cellWidth (hJ' : Tendsto J atTop atTop) :
    Tendsto (cellWidth J) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
    (by norm_num)).comp hJ'
  refine h.congr fun i => ?_
  rw [Function.comp_apply, cellWidth, inv_pow]

omit [IsProbabilityMeasure Q₀] in
 
theorem borel_le_cellFiltration (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hJ' : Tendsto J atTop atTop) :
    (inferInstance : MeasurableSpace ℝ) ≤ ⨆ i, (dyadicGrid hQ hJ).cellFiltration i := by
  refine measurableSpace_le_of_tendsto _
    (f := fun i y => (dyadicIndex (J i) y : ℝ) * (2 ^ J i)⁻¹) (fun i => ?_)
    (tendsto_pi_nhds.2 fun y => ?_)
  · have h1 : Measurable[(dyadicGrid hQ hJ).cellFiltration i] (dyadicIndex (J i)) :=
      comap_measurable _
    have h2 : Measurable fun k : ℤ => (k : ℝ) * (2 ^ J i)⁻¹ := measurable_of_countable _
    exact h2.comp (h1.mono (le_iSup (fun i => (dyadicGrid hQ hJ).cellFiltration i) i) le_rfl)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => abs_dyadicIndex_mul_sub_le (J i) y)
      (tendsto_cellWidth hJ')

 
theorem tendsto_mul_cellWidth (ha : 0 < a) (hJ : Monotone J)
    (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) :
    Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop := by
  set u : ℕ → ℝ := fun i => (cellWidth J i * (a + i + 1) ^ 2)⁻¹ with hu
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ range (2 * n), u i - ∑ i ∈ range n, u i) atTop (𝓝 0) := by
    have h2 := (hs.hasSum.tendsto_sum_nat.comp
      (tendsto_id.const_mul_atTop' (r := 2) (by norm_num))).sub hs.hasSum.tendsto_sum_nat
    rwa [sub_self] at h2
  have h2 (n : ℕ) (hn : 0 < n) :
      ((n : ℝ) * cellWidth J n)⁻¹ ≤
        (a + 2) ^ 2 * (∑ i ∈ range (2 * n), u i - ∑ i ∈ range n, u i) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hw := cellWidth_pos J n
    have h3 : ∀ i ∈ Finset.Ico n (2 * n), (cellWidth J n * ((a + 2) * n) ^ 2)⁻¹ ≤ u i := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have h4 : (i : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hi.2
      have h5 : (0 : ℝ) < a + i + 1 := by positivity
      refine inv_anti₀ (mul_pos (cellWidth_pos J i) (by positivity)) ?_
      refine mul_le_mul (antitone_cellWidth hJ hi.1) (pow_le_pow_left₀ h5.le ?_ 2) (by positivity)
        hw.le
      nlinarith
    have h4 := card_nsmul_le_sum _ _ _ h3
    rw [Finset.sum_Ico_eq_sub _ (by lia : n ≤ 2 * n), Nat.card_Ico, nsmul_eq_mul,
      show 2 * n - n = n by lia] at h4
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by positivity))
    field_simp
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) * cellWidth J n)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 := h1.const_mul ((a + 2) ^ 2)
      rw [mul_zero] at h4
      refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h4
      · exact inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg n) (cellWidth_pos J n).le)
      · filter_upwards [eventually_gt_atTop 0] with n hn using h2 n hn
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact inv_pos.2 (mul_pos (Nat.cast_pos.2 hn) (cellWidth_pos J n))
  exact (tendsto_inv_nhdsGT_zero.comp h3).congr fun n => inv_inv _





theorem refining_grid_terminal_density (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) (n : ℕ)
    (x : Fin n → ℝ) :
    ∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
      let Q := ((dyadicGrid hQ hJ).rule ha).posteriorMean ha n x ω
      (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) = Q ∧
      Q = Q₀.withDensity ((dyadicGrid hQ hJ).terminalDensity a n x ω) ∧ Q ≪ volume ∧
      Tendsto (fun k => tvDist (((dyadicGrid hQ hJ).rule ha).future n k (withStart x k ω)) Q / 2)
        atTop (𝓝 0) := by
  filter_upwards [((dyadicGrid hQ hJ).rule ha).occupation_eq_posteriorMean ha n x,
    (dyadicGrid hQ hJ).ae_posteriorMean_eq_withDensity ha n x
      (ae_summable_dyadicGrid ha hQ hJ hs)] with ω h1 h2
  exact ⟨h1, h2.1, h2.1 ▸ (withDensity_absolutelyContinuous _ _).trans hQ', h2.2⟩




theorem refining_grid_tv_consistency (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hJ' : Tendsto J atTop atTop)
    (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : P ≪ volume) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2)
        atTop (𝓝 0) :=
  (dyadicGrid hQ hJ).ae_tendsto_tvDist_opinion ha (hP.trans hQ)
    (borel_le_cellFiltration hQ hJ hJ') (ae_summable_dyadicGrid ha hQ hJ hs)

end Dyadic

end CovarianceLoss.Intervention
