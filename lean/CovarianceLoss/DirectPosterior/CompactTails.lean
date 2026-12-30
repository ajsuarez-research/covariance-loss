import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Martingale.OptionalStopping


















namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Compact

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

 
theorem exists_compact_tails [PolishSpace E] [BorelSpace E] (q : Measure E) [IsFiniteMeasure q]
    {F : Set E} (hF : F.Finite) :
    ∃ D : ℕ → Set E, Monotone D ∧ (∀ j, IsCompact (D j)) ∧ (∀ j, F ⊆ D j) ∧
      ∀ j, q (D j)ᶜ ≤ 2⁻¹ ^ (3 * j) := by
  have h1 (j : ℕ) : ∃ K : Set E, IsCompact K ∧ q Kᶜ ≤ 2⁻¹ ^ (3 * j) := by
    obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := q)) (2⁻¹ ^ (3 * j)) (ENNReal.pow_pos (by norm_num) _)
    exact ⟨K, hK, h q rfl⟩
  choose K hK hq using h1
  refine ⟨fun j => F ∪ accumulate K j, fun i j hij => union_subset_union_right _
    (monotone_accumulate hij), fun j => hF.isCompact.union (isCompact_accumulate hK j),
    fun j => subset_union_left, fun j => (measure_mono (compl_subset_compl.2 ?_)).trans (hq j)⟩
  exact subset_accumulate.trans subset_union_right

 
theorem isTight_of_eventually [PolishSpace E] [BorelSpace E] {μ : ℕ → Measure E}
    [∀ k, IsFiniteMeasure (μ k)]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ᶠ k in atTop, μ k Kᶜ ≤ ε) :
    IsTightMeasureSet (range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨K, hK, hk⟩ := h ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.1 hk
  have h1 (k : ℕ) : ∃ L : Set E, IsCompact L ∧ μ k Lᶜ ≤ ε := by
    obtain ⟨L, hL, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := μ k)) ε hε
    exact ⟨L, hL, h _ rfl⟩
  choose L hL hLμ using h1
  refine ⟨K ∪ accumulate L m, hK.union (isCompact_accumulate hL m), ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_total m k with hmk | hkm
  · exact (measure_mono (compl_subset_compl.2 subset_union_left)).trans (hm k hmk)
  · refine (measure_mono (compl_subset_compl.2 ?_)).trans (hLμ k)
    exact subset_accumulate.trans ((monotone_accumulate hkm).trans subset_union_right)

end Compact

section Doob

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m₀}

 
theorem measure_exists_lt_le {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (h0 : ∀ k ω, 0 ≤ M k ω)
    {l : ℝ≥0} (hl : 0 < l) :
    μ {ω | ∃ k, (l : ℝ) < M k ω} ≤ ENNReal.ofReal (∫ ω, M 0 ω ∂μ) / l := by
  have hl0 : (l : ℝ≥0∞) ≠ 0 := by exact_mod_cast hl.ne'
  set A : ℕ → Set Ω := fun n => {ω | ∃ k ≤ n, (l : ℝ) < M k ω} with hA
  have h1 : {ω | ∃ k, (l : ℝ) < M k ω} = ⋃ n, A n := by
    ext ω
    simp only [hA, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  have h2 : Monotone A := fun i j hij ω ⟨k, hk, h⟩ => ⟨k, hk.trans hij, h⟩
  have h3 (n : ℕ) : μ (A n) ≤ ENNReal.ofReal (∫ ω, M 0 ω ∂μ) / l := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl ENNReal.coe_ne_top), mul_comm]
    have h4 := maximal_ineq hM.submartingale h0 (ε := l) n
    refine le_trans (mul_le_mul_right (measure_mono ?_) _) (h4.trans ?_)
    · rintro ω ⟨k, hk, h⟩
      exact h.le.trans (Finset.le_sup' (fun k => M k ω)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
    · refine ENNReal.ofReal_le_ofReal ((setIntegral_le_integral (hM.integrable n)
        (ae_of_all _ (h0 n))).trans_eq ?_)
      have h5 := hM.setIntegral_eq (Nat.zero_le n) (MeasurableSet.univ)
      simpa using h5.symm
  rw [h1, h2.measure_iUnion]
  exact iSup_le h3

end Doob

section Opinions

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
  {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {Q : ℕ → Ω → ProbabilityMeasure E} {q : Measure E} {D : ℕ → Set E}

omit [TopologicalSpace E] in
 
theorem measure_tail_le {A : Set E}
    (hQ : Martingale (fun k ω => (Q k ω : Measure E).real A) ℱ μ)
    (hq : ENNReal.ofReal (∫ ω, (Q 0 ω : Measure E).real A ∂μ) ≤ q A) {j : ℕ}
    (hj : q A ≤ 2⁻¹ ^ (3 * j)) :
    μ {ω | ∃ k, (2⁻¹ ^ j : ℝ≥0∞) < (Q k ω : Measure E) A} ≤ 2⁻¹ ^ (2 * j) := by
  have h1 : (0 : ℝ≥0) < 2⁻¹ ^ j := by positivity
  have h2 := measure_exists_lt_le hQ (fun k ω => measureReal_nonneg) h1
  have h3 : {ω | ∃ k, (2⁻¹ ^ j : ℝ≥0∞) < (Q k ω : Measure E) A} =
      {ω | ∃ k, ((2⁻¹ ^ j : ℝ≥0) : ℝ) < (Q k ω : Measure E).real A} := by
    ext ω
    refine exists_congr fun k => ?_
    rw [measureReal_def, ← ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _),
      ENNReal.ofReal_coe_nnreal]
    push_cast
    simp
  rw [h3]
  refine h2.trans ?_
  rw [ENNReal.div_le_iff (by exact_mod_cast h1.ne') ENNReal.coe_ne_top]
  refine (hq.trans hj).trans_eq ?_
  push_cast
  rw [← pow_add]
  congr 1
  ring

omit [TopologicalSpace E] in


theorem ae_eventually_tail_le
    (hQ : ∀ j, Martingale (fun k ω => (Q k ω : Measure E).real (D j)ᶜ) ℱ μ)
    (hq : ∀ j, ENNReal.ofReal (∫ ω, (Q 0 ω : Measure E).real (D j)ᶜ ∂μ) ≤ q (D j)ᶜ)
    (hD : ∀ j, q (D j)ᶜ ≤ 2⁻¹ ^ (3 * j)) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ k, (Q k ω : Measure E) (D j)ᶜ ≤ 2⁻¹ ^ j := by
  have h1 : ∑' j, μ {ω | ∃ k, (2⁻¹ ^ j : ℝ≥0∞) < (Q k ω : Measure E) (D j)ᶜ} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun j =>
      (measure_tail_le (hQ j) (hq j) (hD j)).trans
        (pow_le_pow_right_of_le_one (by norm_num : (2⁻¹ : ℝ≥0∞) ≤ 1) (by omega : j ≤ 2 * j)))
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem h1] with ω hω
  filter_upwards [hω] with j hj k
  exact not_lt.1 fun h => hj ⟨k, h⟩



theorem isTight_opinions_of_tail {ω : Ω} (hK : ∀ j, IsCompact (D j))
    (h : ∀ᶠ j in atTop, ∀ k, (Q k ω : Measure E) (D j)ᶜ ≤ 2⁻¹ ^ j) :
    IsTightMeasureSet (range fun k => (Q k ω : Measure E)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  have h1 : Tendsto (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨j, hj, hj'⟩ := (h.and (h1.eventually (gt_mem_nhds hε))).exists
  refine ⟨D j, hK j, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (hj k).trans hj'.le

end Opinions

end CovarianceLoss.DirectPosterior
