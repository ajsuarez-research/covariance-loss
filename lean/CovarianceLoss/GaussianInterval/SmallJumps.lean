import CovarianceLoss.GaussianInterval.InfiniteClock














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

section Row

variable {Ω : Type*} {D v : ℕ → Ω → ℝ} {b δ : ℝ}



def Running (D v : ℕ → Ω → ℝ) (b δ : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j ≤ k, clock v j ω ≤ 1 ∧ v j ω ≤ δ) ∧ ∀ j < k, |D j ω| ≤ b}

theorem Running.antitone (D v : ℕ → Ω → ℝ) (b δ : ℝ) : Antitone (Running D v b δ) :=
  fun _ _ hij _ h => ⟨fun l hl => h.1 l (hl.trans hij), fun l hl => h.2 l (hl.trans_le hij)⟩

 
noncomputable def stopRow (D v : ℕ → Ω → ℝ) (b δ : ℝ) (f : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  (Running D v b δ k).indicator (f k)

theorem stopRow_of_running {f : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} (h : ω ∈ Running D v b δ k) {i : ℕ}
    (hi : i ≤ k) : stopRow D v b δ f i ω = f i ω :=
  Set.indicator_of_mem (Running.antitone D v b δ hi h) _

theorem sum_stopRow_of_running {f : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} (h : ω ∈ Running D v b δ k) {i : ℕ}
    (hi : i ≤ k + 1) : ∑ j ∈ range i, stopRow D v b δ f j ω = ∑ j ∈ range i, f j ω :=
  sum_congr rfl fun _ hj =>
    stopRow_of_running h (Nat.lt_succ_iff.1 ((mem_range.1 hj).trans_le hi))

theorem stopRow_variance_le (hδ0 : 0 ≤ δ) (k : ℕ) (ω : Ω) : stopRow D v b δ v k ω ≤ δ :=
  Set.indicator_apply_le' (fun h => (h.1 k le_rfl).2) fun _ => hδ0

 
theorem clock_stopRow_le (hδ0 : 0 ≤ δ) (k : ℕ) (ω : Ω) :
    clock (stopRow D v b δ v) k ω ≤ 1 + δ := by
  induction k with
  | zero =>
    rw [clock_zero]
    linarith
  | succ k ih =>
    rw [clock_succ]
    by_cases h : ω ∈ Running D v b δ k
    · have h1 : clock (stopRow D v b δ v) k ω = clock v k ω := sum_stopRow_of_running h k.le_succ
      rw [h1]
      exact add_le_add (h.1 k le_rfl).1 (stopRow_variance_le hδ0 k ω)
    · have h1 : stopRow D v b δ v k ω = 0 := Set.indicator_of_notMem h _
      rwa [h1, add_zero]

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}

namespace DifferenceRow

theorem stronglyMeasurable_clock_of_le (h : DifferenceRow μ ℱ 1 D v) {j k : ℕ} (hj : j ≤ k) :
    StronglyMeasurable[ℱ k] (clock v j) := by
  cases j with
  | zero =>
    have h1 : clock v 0 = fun _ => 0 := funext fun ω => clock_zero v ω
    rw [h1]
    exact stronglyMeasurable_const
  | succ i => exact (h.stronglyMeasurable_clock i).mono (ℱ.mono ((Nat.le_succ i).trans hj))

theorem measurableSet_running (h : DifferenceRow μ ℱ 1 D v) (b δ : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (Running D v b δ k) := by
  have h1 : Running D v b δ k = (⋂ (j : ℕ) (_ : j ≤ k), {ω | clock v j ω ≤ 1} ∩ {ω | v j ω ≤ δ}) ∩
      ⋂ (j : ℕ) (_ : j < k), {ω | |D j ω| ≤ b} := by
    ext ω
    simp only [Running, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h1]
  refine MeasurableSet.inter (.iInter fun j => .iInter fun hj => MeasurableSet.inter ?_ ?_)
    (.iInter fun j => .iInter fun hj => ?_)
  · exact measurableSet_le (h.stronglyMeasurable_clock_of_le hj).measurable measurable_const
  · exact measurableSet_le ((h.adapted_variance j).mono (ℱ.mono hj)).measurable measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp
      ((h.adapted j).mono (ℱ.mono hj)).measurable) measurable_const

variable [IsProbabilityMeasure μ]

 
theorem stop (h : DifferenceRow μ ℱ 1 D v) (b δ : ℝ) :
    DifferenceRow μ ℱ 1 (stopRow D v b δ D) (stopRow D v b δ v) := by
  have h1 := h.weight (w := fun k => (Running D v b δ k).indicator fun _ => 1)
    (fun k => stronglyMeasurable_const.indicator (h.measurableSet_running b δ k)) (Λ := 1)
      fun k ω => by
        by_cases hω : ω ∈ Running D v b δ k
        · rw [Set.indicator_of_mem hω, abs_one]
        · rw [Set.indicator_of_notMem hω, abs_zero]
          exact zero_le_one
  have h2 (f : ℕ → Ω → ℝ) : (fun k ω => (Running D v b δ k).indicator (fun _ => (1 : ℝ)) ω *
      f k ω) = stopRow D v b δ f := by
    funext k ω
    by_cases hω : ω ∈ Running D v b δ k
    · rw [Set.indicator_of_mem hω, one_mul, stopRow, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, zero_mul, stopRow, Set.indicator_of_notMem hω]
  have h3 : (fun k ω => (Running D v b δ k).indicator (fun _ => (1 : ℝ)) ω ^ 2 * v k ω) =
      stopRow D v b δ v := by
    rw [← h2 v]
    funext k ω
    by_cases hω : ω ∈ Running D v b δ k
    · rw [Set.indicator_of_mem hω, one_pow]
    · rw [Set.indicator_of_notMem hω, zero_pow two_ne_zero]
  rwa [h2 D, h3, one_mul] at h1



theorem sum_integral_cube_stopRow_le (h : DifferenceRow μ ℱ 1 D v) (hb : 0 ≤ b) (hδ0 : 0 ≤ δ)
    (K : ℕ) : ∑ k ∈ range K, ∫ ω, |stopRow D v b δ D k ω| ^ 3 ∂μ ≤
      b * (1 + δ) + μ.real {ω | ∃ k, b < |D k ω|} := by
  have hS := h.stop b δ
  let A : ℕ → Set Ω := fun k => Running D v b δ k ∩ {ω | b < |D k ω|}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    ((ℱ.le k) _ (h.measurableSet_running b δ k)).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (h.measurable k)))
  have hd : Pairwise (Function.onFun Disjoint A) := by
    have h1 (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
      refine Set.disjoint_left.2 fun ω hi hj => ?_
      exact absurd hi.2 (not_lt.2 (hj.1.2 i hij))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h2 | h2
    · exact h1 i j h2
    · exact (h1 j i h2).symm
  have h1 (k : ℕ) : ∫ ω, |stopRow D v b δ D k ω| ^ 3 ∂μ ≤
      b * ∫ ω, stopRow D v b δ v k ω ∂μ + μ.real (A k) := by
    have hi : Integrable ((A k).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hA k)
    rw [← hS.integral_sq_step k, ← integral_const_mul, ← integral_indicator_one (hA k),
      ← integral_add ((hS.integrable_pow k 2).const_mul b) hi]
    refine integral_mono_ae (hS.integrable_abs_pow k 3)
      (((hS.integrable_pow k 2).const_mul b).add hi) ?_
    filter_upwards [h.bound k] with ω hω
    by_cases h2 : ω ∈ Running D v b δ k
    · rw [stopRow_of_running h2 le_rfl]
      by_cases h3 : b < |D k ω|
      · rw [Set.indicator_of_mem (show ω ∈ A k from ⟨h2, h3⟩), Pi.one_apply]
        have h4 : |D k ω| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hω
        have h5 : 0 ≤ b * D k ω ^ 2 := mul_nonneg hb (sq_nonneg _)
        linarith
      · rw [Set.indicator_of_notMem (show ω ∉ A k from fun h4 => h3 h4.2), add_zero, ← sq_abs]
        have h4 := mul_le_mul_of_nonneg_right (not_lt.1 h3) (sq_nonneg |D k ω|)
        calc |D k ω| ^ 3 = |D k ω| * |D k ω| ^ 2 := by ring
          _ ≤ _ := h4
    · have h3 : stopRow D v b δ D k ω = 0 := Set.indicator_of_notMem h2 _
      rw [h3, Set.indicator_of_notMem (show ω ∉ A k from fun h4 => h2 h4.1)]
      simp
  have h2 : ∑ k ∈ range K, μ.real (A k) ≤ μ.real {ω | ∃ k, b < |D k ω|} := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij => hd hij) fun k _ => hA k]
    refine measureReal_mono ?_
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨k, -, hk⟩ := hω
    exact ⟨k, hk.2⟩
  have h3 : ∑ k ∈ range K, ∫ ω, stopRow D v b δ v k ω ∂μ ≤ 1 + δ := by
    rw [← integral_finsetSum _ fun j _ => hS.integrable_variance j]
    exact hS.integral_sum_variance_le (ae_of_all _ fun ω => clock_stopRow_le hδ0 K ω)
  refine (sum_le_sum fun k _ => h1 k).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left h3 hb) h2

 
theorem measure_large_variance_le (h : DifferenceRow μ ℱ 1 D v) (hb : 0 ≤ b) (hδ : 0 < δ) :
    μ {ω | ∃ k, ω ∈ Running D v b 1 k ∧ δ < v k ω} ≤
      ENNReal.ofReal ((2 * b + μ.real {ω | ∃ k, b < |D k ω|}) / δ ^ 2) := by
  have hS := h.stop b 1
  have hδ2 : 0 < δ ^ 2 := by positivity
  refine measure_exists_le_of_forall fun K => ?_
  have h1 (k : ℕ) : μ {ω | ω ∈ Running D v b 1 k ∧ δ < v k ω} ≤
      ENNReal.ofReal ((∫ ω, |stopRow D v b 1 D k ω| ^ 3 ∂μ) / δ ^ 2) := by
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => sq_nonneg
      (stopRow D v b 1 v k ω)) (hS.integral_variance_sq_le k).1 (δ ^ 2)
    have h3 : μ {ω | ω ∈ Running D v b 1 k ∧ δ < v k ω} ≤
        μ {ω | δ ^ 2 ≤ stopRow D v b 1 v k ω ^ 2} := by
      refine measure_mono fun ω hω => ?_
      change δ ^ 2 ≤ stopRow D v b 1 v k ω ^ 2
      rw [stopRow_of_running hω.1 le_rfl]
      exact pow_le_pow_left₀ hδ.le hω.2.le 2
    refine h3.trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hδ2, mul_comm]
    exact h2.trans ((hS.integral_variance_sq_le k).2.trans (hS.integral_pow_four_le_cube k))
  have h4 : {ω | ∃ i ≤ K, ω ∈ Running D v b 1 i ∧ δ < v i ω} ⊆
      ⋃ k ∈ range (K + 1), {ω | ω ∈ Running D v b 1 k ∧ δ < v k ω} := by
    rintro ω ⟨i, hi, hω⟩
    exact Set.mem_biUnion (mem_range.2 (Nat.lt_succ_iff.2 hi)) hω
  refine (measure_mono h4).trans ((measure_biUnion_finset_le _ _).trans
    ((sum_le_sum fun k _ => h1 k).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg
    (integral_nonneg fun ω => by positivity) hδ2.le, ← sum_div]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hδ2.le)
  have h5 := h.sum_integral_cube_stopRow_le hb zero_le_one (K + 1)
  linarith




theorem ae_running (h : DifferenceRow μ ℱ 1 D v) : ∀ᵐ ω ∂μ, (¬∃ k, b < |D k ω|) →
    (¬∃ k, ω ∈ Running D v b 1 k ∧ δ < v k ω) → ∀ k, clock v k ω ≤ 1 →
      ω ∈ Running D v b δ k := by
  filter_upwards [h.variance_nonneg, h.variance_le] with ω h1 h2 h3 h4 k hk
  have h5 (j : ℕ) : |D j ω| ≤ b := not_lt.1 fun h6 => h3 ⟨j, h6⟩
  have h6 (j : ℕ) (hj : j ≤ k) : clock v j ω ≤ 1 := (monotone_clock h1 hj).trans hk
  refine ⟨fun j hj => ⟨h6 j hj, not_lt.1 fun h7 => h4 ⟨j, ⟨fun i hi => ⟨h6 i (hi.trans hj), ?_⟩,
    fun i _ => h5 i⟩, h7⟩⟩, fun j _ => h5 j⟩
  simpa using h2 i

end DifferenceRow

end Row

end CovarianceLoss.GaussianInterval
