import CovarianceLoss.MartingaleArray.Row













namespace CovarianceLoss.MartingaleArray

open MeasureTheory ProbabilityTheory Filter Finset

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {Y : ℕ → Ω → ℝ} {M : ℝ}

 
noncomputable def stoppedRow (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (M : ℝ)
    (k : ℕ) : Ω → ℝ :=
  {ω | rowSum (predVar μ ℱ Y) (k + 1) ω ≤ M}.indicator (Y k)

theorem measurableSet_level (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (M : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] {ω | rowSum (predVar μ ℱ Y) (k + 1) ω ≤ M} :=
  measurableSet_le (stronglyMeasurable_rowSum_predVar le_rfl).measurable measurable_const

theorem stoppedRow_sq (k : ℕ) : (fun ω => stoppedRow μ ℱ Y M k ω ^ 2) =
    {ω | rowSum (predVar μ ℱ Y) (k + 1) ω ≤ M}.indicator fun ω => Y k ω ^ 2 := by
  funext ω
  by_cases h : ω ∈ {ω | rowSum (predVar μ ℱ Y) (k + 1) ω ≤ M}
  · rw [stoppedRow, Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [stoppedRow, Set.indicator_of_notMem h, Set.indicator_of_notMem h, sq, mul_zero]

theorem predVar_stoppedRow (h : DifferenceRow μ ℱ Y) (M : ℝ) (k : ℕ) :
    predVar μ ℱ (stoppedRow μ ℱ Y M) k =ᵐ[μ]
      {ω | rowSum (predVar μ ℱ Y) (k + 1) ω ≤ M}.indicator (predVar μ ℱ Y k) := by
  unfold predVar
  rw [stoppedRow_sq]
  exact condExp_indicator (h.memLp k).integrable_sq (measurableSet_level μ ℱ Y M k)

theorem DifferenceRow.stopped [IsProbabilityMeasure μ] (h : DifferenceRow μ ℱ Y) (M : ℝ) :
    DifferenceRow μ ℱ (stoppedRow μ ℱ Y M) where
  adapted k := (h.adapted k).indicator (ℱ.mono k.le_succ _ (measurableSet_level μ ℱ Y M k))
  memLp k := (h.memLp k).indicator
    (ℱ.le k _ (measurableSet_level μ ℱ Y M k)).nullMeasurableSet
  centred k := by
    refine (condExp_indicator ((h.memLp k).integrable one_le_two)
      (measurableSet_level μ ℱ Y M k)).trans ?_
    filter_upwards [h.centred k] with ω hω
    rw [Set.indicator_apply, hω]
    split_ifs <;> rfl

 
theorem rowSum_predVar_stoppedRow_le (h : DifferenceRow μ ℱ Y) (hM : 0 ≤ M) :
    ∀ᵐ ω ∂μ, ∀ K, rowSum (predVar μ ℱ (stoppedRow μ ℱ Y M)) K ω ≤ M := by
  filter_upwards [ae_all_iff.2 (predVar_stoppedRow h M), predVar_nonneg μ ℱ Y] with ω h1 h2 K
  have key : rowSum (predVar μ ℱ (stoppedRow μ ℱ Y M)) K ω ≤ M ∧
      rowSum (predVar μ ℱ (stoppedRow μ ℱ Y M)) K ω ≤ rowSum (predVar μ ℱ Y) K ω := by
    induction K with
    | zero => simpa [rowSum] using hM
    | succ K ih =>
      rw [rowSum_succ, h1 K]
      by_cases h3 : ω ∈ {ω | rowSum (predVar μ ℱ Y) (K + 1) ω ≤ M}
      · rw [Set.indicator_of_mem h3]
        have h4 : rowSum (predVar μ ℱ Y) (K + 1) ω ≤ M := h3
        rw [rowSum_succ] at h4 ⊢
        constructor <;> linarith [ih.2]
      · rw [Set.indicator_of_notMem h3, add_zero, rowSum_succ]
        exact ⟨ih.1, by linarith [ih.2, h2 K]⟩
  exact key.1

 
theorem rowSum_stoppedRow_eq (h : DifferenceRow μ ℱ Y) (M : ℝ) :
    ∀ᵐ ω ∂μ, ∀ K, rowSum (predVar μ ℱ Y) K ω ≤ M →
      rowSum (stoppedRow μ ℱ Y M) K ω = rowSum Y K ω ∧
        rowSum (predVar μ ℱ (stoppedRow μ ℱ Y M)) K ω = rowSum (predVar μ ℱ Y) K ω := by
  filter_upwards [ae_all_iff.2 (predVar_stoppedRow h M), monotone_rowSum_predVar μ ℱ Y]
    with ω h1 h2 K hK
  have h3 (k : ℕ) (hk : k ∈ range K) : ω ∈ {ω | rowSum (predVar μ ℱ Y) (k + 1) ω ≤ M} :=
    (h2 (Nat.succ_le_of_lt (mem_range.1 hk))).trans hK
  refine ⟨sum_congr rfl fun k hk => ?_, sum_congr rfl fun k hk => ?_⟩
  · rw [stoppedRow, Set.indicator_of_mem (h3 k hk)]
  · rw [h1 k, Set.indicator_of_mem (h3 k hk)]

 
theorem truncated_stoppedRow_le [IsProbabilityMeasure μ] (h : DifferenceRow μ ℱ Y) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) (k : ℕ) :
    ∫ ω in {ω | ε ≤ |stoppedRow μ ℱ Y M k ω|}, stoppedRow μ ℱ Y M k ω ^ 2 ∂μ ≤
      ∫ ω in {ω | ε ≤ |Y k ω|}, Y k ω ^ 2 ∂μ := by
  obtain ⟨i1, e1⟩ := integrable_truncated ((h.stopped M).memLp k) ε
  obtain ⟨i2, e2⟩ := integrable_truncated (h.memLp k) ε
  rw [← e1, ← e2]
  refine integral_mono i1 i2 fun ω => ?_
  by_cases h1 : ω ∈ {ω | rowSum (predVar μ ℱ Y) (k + 1) ω ≤ M}
  · have h2 : stoppedRow μ ℱ Y M k ω = Y k ω := by rw [stoppedRow, Set.indicator_of_mem h1]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, h2]
    exact le_rfl
  · have h2 : stoppedRow μ ℱ Y M k ω = 0 := by rw [stoppedRow, Set.indicator_of_notMem h1]
    have h3 : ω ∉ {ω | ε ≤ |stoppedRow μ ℱ Y M k ω|} := by
      simp only [Set.mem_ofPred_eq, h2, abs_zero, not_le]
      exact hε
    rw [Set.indicator_of_notMem h3]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

end CovarianceLoss.MartingaleArray
