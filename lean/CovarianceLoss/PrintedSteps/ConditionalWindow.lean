import CovarianceLoss.Interior.BinaryNecessity
import CovarianceLoss.Interior.TestSchedule





















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Intervention CovarianceLoss.Interior
open scoped ENNReal Topology

section Index

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
  {J : Ω → ℕ} {s : Finset ℕ}

 
theorem setIntegral_index (hJ : Measurable[m₀] J) (hs : ∀ ω, J ω ∈ s) (β : ℕ → ℝ) (A : Set Ω) :
    ∫ ω in A, β (J ω) ∂μ = ∑ j ∈ s, μ.real (A ∩ J ⁻¹' {j}) * β j := by
  have hj (j : ℕ) : MeasurableSet[m₀] (J ⁻¹' {j}) := hJ (measurableSet_singleton j)
  have h1 (ω : Ω) : β (J ω) = ∑ j ∈ s, (J ⁻¹' {j}).indicator (fun _ => β j) ω := by
    rw [Finset.sum_eq_single (J ω)]
    · simp
    · exact fun j _ h => Set.indicator_of_notMem (s := J ⁻¹' {j})
        (fun h2 => h (Set.mem_singleton_iff.1 (Set.mem_preimage.1 h2)).symm) _
    · exact fun h => absurd (hs ω) h
  simp only [h1]
  rw [integral_finsetSum _ fun j _ => (integrable_const _).indicator (hj j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (hj j), measureReal_restrict_apply (hj j), smul_eq_mul,
    Set.inter_comm]

 
theorem measurableSet_mem_index (hJ : Measurable[m₀] J) {F : ℕ → Set Ω}
    (hF : ∀ j, MeasurableSet[m₀] (F j)) : MeasurableSet[m₀] {ω | ω ∈ F (J ω)} := by
  have h : {ω | ω ∈ F (J ω)} = ⋃ j, J ⁻¹' {j} ∩ F j := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun j => (hJ (measurableSet_singleton j)).inter (hF j)

theorem setIntegral_indicator_index (hJ : Measurable[m₀] J) (hs : ∀ ω, J ω ∈ s) {F : Set Ω}
    (hF : MeasurableSet[m₀] F) (A : Set Ω) :
    ∫ ω in A, F.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∑ j ∈ s, μ.real (A ∩ J ⁻¹' {j} ∩ F) := by
  have h := setIntegral_index (μ := μ) hJ hs (fun _ => 1) (A ∩ F)
  rw [setIntegral_indicator hF, h]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_one, Set.inter_right_comm]




theorem condProb_le_of_index (hm : m ≤ m₀) (hJ : Measurable[m] J) (hs : ∀ ω, J ω ∈ s) {F : Set Ω}
    (hF : MeasurableSet[m₀] F) {β : ℕ → ℝ}
    (h : ∀ G, MeasurableSet[m] G → ∀ j ∈ s,
      μ.real (G ∩ J ⁻¹' {j} ∩ F) ≤ μ.real (G ∩ J ⁻¹' {j}) * β j) :
    ∀ᵐ ω ∂μ, (μ⟦F|m⟧) ω ≤ β (J ω) := by
  have hJ' : Measurable[m₀] J := hJ.mono hm le_rfl
  have hFi : Integrable (F.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hF
  have hβm : Measurable[m] fun ω => β (J ω) := (measurable_of_countable β).comp hJ
  have hβi : Integrable (fun ω => β (J ω)) μ := by
    refine Integrable.of_bound (hβm.mono hm le_rfl).aestronglyMeasurable (∑ j ∈ s, |β j|)
      (ae_of_all _ fun ω => ?_)
    exact single_le_sum (f := fun j => |β j|) (fun j _ => abs_nonneg _) (hs ω)
  refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp) (hβi.trim hm hβm.stronglyMeasurable)
    fun G hG _ => ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hG, setIntegral_condExp hm hFi hG,
    ← setIntegral_trim hm hβm.stronglyMeasurable hG, setIntegral_indicator_index hJ' hs hF,
    setIntegral_index hJ' hs]
  exact sum_le_sum fun j hj => h G hG j hj

 
theorem condProb_eq_of_index (hm : m ≤ m₀) (hJ : Measurable[m] J) (hs : ∀ ω, J ω ∈ s) {F : Set Ω}
    (hF : MeasurableSet[m₀] F) {β : ℕ → ℝ}
    (h : ∀ G, MeasurableSet[m] G → ∀ j ∈ s,
      μ.real (G ∩ J ⁻¹' {j} ∩ F) = μ.real (G ∩ J ⁻¹' {j}) * β j) :
    μ⟦F|m⟧ =ᵐ[μ] fun ω => β (J ω) := by
  have hJ' : Measurable[m₀] J := hJ.mono hm le_rfl
  have hFi : Integrable (F.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hF
  have hβm : Measurable[m] fun ω => β (J ω) := (measurable_of_countable β).comp hJ
  have hβi : Integrable (fun ω => β (J ω)) μ := by
    refine Integrable.of_bound (hβm.mono hm le_rfl).aestronglyMeasurable (∑ j ∈ s, |β j|)
      (ae_of_all _ fun ω => ?_)
    exact single_le_sum (f := fun j => |β j|) (fun j _ => abs_nonneg _) (hs ω)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hFi (fun G _ _ => hβi.integrableOn)
    (fun G hG _ => ?_) hβm.aestronglyMeasurable).symm
  rw [setIntegral_indicator_index hJ' hs hF, setIntegral_index hJ' hs]
  exact sum_congr rfl fun j hj => (h G hG j hj).symm

end Index

section Observed



def observedCoins (k : ℕ) (ω : ℕ → Bool) (i : ℕ) : Bool :=
  if i < horizon k ∨ windowStop (k + 1) (windowIndex (k + 1) ω) ≤ i ∧ i < horizon (k + 1) then ω i
  else false




abbrev observedField (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (observedCoins k) MeasurableSpace.pi

 
def observedIndices (k j : ℕ) : Finset ℕ :=
  range (horizon k) ∪ Ico (windowStop (k + 1) j) (horizon (k + 1))

variable {k : ℕ}

theorem observedCoins_of_mem {ω : ℕ → Bool} {i : ℕ}
    (hi : i ∈ observedIndices k (windowIndex (k + 1) ω)) : observedCoins k ω i = ω i := by
  refine ite_eq_left ?_
  rcases mem_union.1 hi with h | h
  · exact Or.inl (mem_range.1 h)
  · exact Or.inr (mem_Ico.1 h)

theorem observedCoins_of_notMem {ω : ℕ → Bool} {i : ℕ}
    (hi : i ∉ observedIndices k (windowIndex (k + 1) ω)) : observedCoins k ω i = false := by
  refine ite_eq_right fun h => hi ?_
  rcases h with h | h
  · exact mem_union_left _ (mem_range.2 h)
  · exact mem_union_right _ (mem_Ico.2 h)

 
theorem windowIndex_eq_of_observed {ω ω' : ℕ → Bool} {j : ℕ}
    (h : ∀ i ∈ observedIndices k j, ω i = ω' i) :
    windowIndex (k + 1) ω = windowIndex (k + 1) ω' :=
  dependsOn_windowIndex (k + 1) fun i hi => h i (mem_union_left _ (mem_range.2
    ((mem_range.1 (mem_coe.1 hi)).trans_le (succ_le_horizon k))))

theorem windowIndex_observedCoins (ω : ℕ → Bool) :
    windowIndex (k + 1) (observedCoins k ω) = windowIndex (k + 1) ω :=
  windowIndex_eq_of_observed (j := windowIndex (k + 1) ω) fun _ hi => observedCoins_of_mem hi

theorem measurable_observedCoins (k : ℕ) : Measurable (observedCoins k) := by
  refine Measurable.of_eval fun i => ?_
  exact Measurable.ite (measurable_windowIndex (k + 1) (MeasurableSet.of_discrete
    (s := {j | i < horizon k ∨ windowStop (k + 1) j ≤ i ∧ i < horizon (k + 1)})))
    (measurable_pi_apply i) measurable_const

theorem observedField_le (k : ℕ) : observedField k ≤ MeasurableSpace.pi :=
  (measurable_observedCoins k).comap_le

 
theorem measurable_windowIndex_observedField (k : ℕ) :
    Measurable[observedField k] (windowIndex (k + 1)) := by
  have h : windowIndex (k + 1) = windowIndex (k + 1) ∘ observedCoins k :=
    funext fun ω => (windowIndex_observedCoins ω).symm
  rw [h]
  exact (measurable_windowIndex (k + 1)).comp (comap_measurable _)

 
theorem exists_preimage_of_dependsOn {T : Finset ℕ} {D : Set (ℕ → Bool)}
    (hD : DependsOn (· ∈ D) (T : Set ℕ)) :
    ∃ s : Set (T → Bool), D = (fun (ω : ℕ → Bool) (i : T) => ω i) ⁻¹' s := by
  refine ⟨(fun (ω : ℕ → Bool) (i : T) => ω i) '' D, Set.Subset.antisymm
    (Set.subset_preimage_image _ _) ?_⟩
  rintro ω ⟨ω', h1, h2⟩
  exact (hD fun i hi => congrFun h2 ⟨i, hi⟩).mp h1




theorem measurableSet_observedField_iff {G : Set (ℕ → Bool)} :
    MeasurableSet[observedField k] G ↔ ∀ j ∈ Icc 1 (k + 1),
      DependsOn (· ∈ G ∩ windowIndex (k + 1) ⁻¹' {j}) (observedIndices k j : Set ℕ) := by
  constructor
  · rintro ⟨S, -, rfl⟩ j - ω ω' h
    have h1 : windowIndex (k + 1) ω = windowIndex (k + 1) ω' := windowIndex_eq_of_observed h
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, h1, eq_iff_iff,
      and_congr_left_iff]
    intro h2
    have h3 : observedCoins k ω = observedCoins k ω' := by
      funext i
      by_cases hi : i ∈ observedIndices k j
      · rw [observedCoins_of_mem (by rwa [h1, h2]), observedCoins_of_mem (by rwa [h2]), h i hi]
      · rw [observedCoins_of_notMem (by rwa [h1, h2]), observedCoins_of_notMem (by rwa [h2])]
    rw [h3]
  · intro h
    have hmem (ω : ℕ → Bool) : windowIndex (k + 1) ω ∈ Icc 1 (k + 1) :=
      mem_Icc.2 ⟨one_le_windowIndex _ _, windowIndex_le (Nat.le_add_left 1 k) ω⟩
    refine ⟨G, ?_, ?_⟩
    · have h1 : G = ⋃ j ∈ Icc 1 (k + 1), G ∩ windowIndex (k + 1) ⁻¹' {j} := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          exists_prop]
        exact ⟨fun h2 => ⟨_, hmem ω, h2, rfl⟩, fun ⟨_, _, h2, _⟩ => h2⟩
      rw [h1]
      exact Finset.measurableSet_biUnion _ fun j hj => measurableSet_of_dependsOn (h j hj)
    · ext ω
      have h1 := h _ (hmem ω) (x := observedCoins k ω) (y := ω) fun i hi => observedCoins_of_mem hi
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        windowIndex_observedCoins, and_true, eq_iff_iff] at h1
      exact h1

theorem disjoint_observedIndices {j : ℕ} :
    Disjoint (observedIndices k j) (Ico (horizon k) (windowStart (k + 1) j)) := by
  rw [disjoint_left]
  intro i hi hi'
  rw [mem_Ico] at hi'
  have h1 := windowStart_le_windowStop (k + 1) j
  rcases mem_union.1 hi with h2 | h2
  · have := mem_range.1 h2
    omega
  · have := mem_Ico.1 h2
    omega

end Observed

section Binomial



theorem measureReal_inter_coinCount_eq {A T : Finset ℕ} (h : Disjoint T A) {D : Set (ℕ → Bool)}
    (hD : DependsOn (· ∈ D) (T : Set ℕ)) (i : ℕ) :
    coinLaw.real (D ∩ {ω | coinCount A ω = i}) =
      coinLaw.real D * ((#A).choose i / 2 ^ #A) := by
  obtain ⟨s, hs⟩ := exists_preimage_of_dependsOn hD
  have h1 := (indepFun_coinCount h).measure_inter_preimage_eq_mul s {i}
    (Set.to_countable s).measurableSet (measurableSet_singleton i)
  rw [← hs] at h1
  rw [← measureReal_coinCount, measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul]
  exact congrArg _ h1




theorem condProb_coinCount (k i : ℕ) :
    coinLaw⟦{ω | coinCount (Ico (horizon k) (windowStart (k + 1) (windowIndex (k + 1) ω))) ω =
        i}|observedField k⟧ =ᵐ[coinLaw] fun ω =>
      ((windowStart (k + 1) (windowIndex (k + 1) ω) - horizon k).choose i : ℝ) /
        2 ^ (windowStart (k + 1) (windowIndex (k + 1) ω) - horizon k) := by
  have hF : MeasurableSet {ω : ℕ → Bool |
      coinCount (Ico (horizon k) (windowStart (k + 1) (windowIndex (k + 1) ω))) ω = i} :=
    measurableSet_mem_index (measurable_windowIndex (k + 1))
      (F := fun j => {ω | coinCount (Ico (horizon k) (windowStart (k + 1) j)) ω = i})
      fun j => measurable_coinCount _ (measurableSet_singleton i)
  refine condProb_eq_of_index (observedField_le k) (measurable_windowIndex_observedField k)
    (s := Icc 1 (k + 1)) (fun ω => mem_Icc.2 ⟨one_le_windowIndex _ _,
      windowIndex_le (Nat.le_add_left 1 k) ω⟩) hF
    (β := fun j => ((windowStart (k + 1) j - horizon k).choose i : ℝ) /
      2 ^ (windowStart (k + 1) j - horizon k)) fun G hG j hj => ?_
  have h1 := measureReal_inter_coinCount_eq disjoint_observedIndices
    (measurableSet_observedField_iff.1 hG j hj) i
  rw [Nat.card_Ico] at h1
  rw [← h1]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    rw [h3] at h4
    exact ⟨⟨h2, h3⟩, h4⟩
  · rintro ⟨⟨h2, h3⟩, h4⟩
    refine ⟨⟨h2, h3⟩, ?_⟩
    rw [h3]
    exact h4

 
theorem two_mul_horizon_le_windowStart {k j : ℕ} (hj : j ≤ k + 1) :
    2 * horizon k ≤ windowStart (k + 1) j := by
  have h1 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
  calc 2 * horizon k = horizon k * 2 := mul_comm _ _
    _ ≤ horizon k * 2 ^ (k + 1) := Nat.mul_le_mul_left _ h1
    _ ≤ windowStart (k + 1) j := horizon_mul_le_windowStart hj

 
theorem inv_sqrt_gap_le {k j : ℕ} (hj : j ≤ k + 1) :
    (√(((windowStart (k + 1) j - horizon k : ℕ) : ℝ) + 1))⁻¹ ≤
      √2 * (√(windowStart (k + 1) j : ℝ))⁻¹ := by
  have h1 : (0 : ℝ) < windowStart (k + 1) j := by exact_mod_cast windowStart_pos (k + 1) j
  have h2 : (windowStart (k + 1) j : ℝ) ≤
      2 * (((windowStart (k + 1) j - horizon k : ℕ) : ℝ) + 1) := by
    have h3 := two_mul_horizon_le_windowStart hj
    have h4 : windowStart (k + 1) j ≤ 2 * (windowStart (k + 1) j - horizon k + 1) := by omega
    exact_mod_cast h4
  have h5 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_mul zero_le_two] at h5
  have h6 : 0 < √(((windowStart (k + 1) j - horizon k : ℕ) : ℝ) + 1) :=
    Real.sqrt_pos.2 (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 h1), inv_mul_eq_div, div_le_iff₀ h6]
  exact h5

 
theorem condProb_coinCount_le (k i : ℕ) : ∀ᵐ ω ∂coinLaw,
    (coinLaw⟦{ω | coinCount (Ico (horizon k) (windowStart (k + 1) (windowIndex (k + 1) ω))) ω =
        i}|observedField k⟧) ω ≤
      √2 * (√(windowStart (k + 1) (windowIndex (k + 1) ω) : ℝ))⁻¹ := by
  filter_upwards [condProb_coinCount k i] with ω hω
  rw [hω]
  exact (choose_div_le _ _).trans
    (inv_sqrt_gap_le (windowIndex_le (Nat.le_add_left 1 k) ω))

end Binomial

section Interval

variable {a : ℝ} (ha : 0 ≤ a) {R : ℝ}





theorem windowForecast_near_iff (k : ℕ) {ω : ℕ → Bool} {j : ℕ} (hj : windowIndex (k + 1) ω = j) :
    √(horizon (k + 1)) * |windowForecast ha (horizon (k + 1)) ω - 1 / 2| ≤ R ↔
      |coinSum (Ico (horizon k) (windowStart (k + 1) j)) ω +
        ((a + horizon k) * (windowForecast ha (horizon k) ω - 1 / 2) +
          (a + windowStart (k + 1) j) / (a + windowStop (k + 1) j) *
            coinSum (Ico (windowStop (k + 1) j) (horizon (k + 1))) ω)| ≤
        R * ((a + horizon (k + 1)) / √(horizon (k + 1))) *
          ((a + windowStart (k + 1) j) / (a + windowStop (k + 1) j)) := by
  have hN : (0 : ℝ) < horizon (k + 1) := by exact_mod_cast horizon_pos (k + 1)
  have hA : (0 : ℝ) < a + windowStart (k + 1) j :=
    add_pos_of_nonneg_of_pos ha (by exact_mod_cast windowStart_pos (k + 1) j)
  have hB : (0 : ℝ) < a + windowStop (k + 1) j :=
    add_pos_of_nonneg_of_pos ha (by exact_mod_cast windowStop_pos (k + 1) j)
  have hs : 0 < √(horizon (k + 1) : ℝ) := Real.sqrt_pos.2 hN
  have e := windowForecast_horizon ha k ω hj
  set N := (horizon (k + 1) : ℝ)
  set A := a + (windowStart (k + 1) j : ℝ)
  set B := a + (windowStop (k + 1) j : ℝ)
  set x := windowForecast ha (horizon (k + 1)) ω - 1 / 2
  set y := (a + horizon k) * (windowForecast ha (horizon k) ω - 1 / 2)
  set S := coinSum (Ico (horizon k) (windowStart (k + 1) j)) ω
  set S' := coinSum (Ico (windowStop (k + 1) j) (horizon (k + 1))) ω
  have hN' : 0 < a + N := by positivity
  have h1 : S + (y + A / B * S') = (a + N) * (A / B) * x := by
    rw [mul_right_comm, e]
    field_simp
    ring
  have h2 : 0 < (a + N) * (A / B) := by positivity
  rw [h1, abs_mul, abs_of_pos h2]
  constructor
  · intro h
    calc (a + N) * (A / B) * |x| = (a + N) / √N * (A / B) * (√N * |x|) := by field_simp
      _ ≤ (a + N) / √N * (A / B) * R := mul_le_mul_of_nonneg_left h (by positivity)
      _ = R * ((a + N) / √N) * (A / B) := by ring
  · intro h
    have h3 : (a + N) * (A / B) * |x| = (a + N) / √N * (A / B) * (√N * |x|) := by field_simp
    have h4 : R * ((a + N) / √N) * (A / B) = (a + N) / √N * (A / B) * R := by ring
    rw [h3, h4] at h
    exact le_of_mul_le_mul_left h (by positivity)

omit ha in
 
theorem intervalLength_le (ha : 0 ≤ a) (hR : 0 ≤ R) (k j : ℕ) :
    2 * (R * ((a + horizon k) / √(horizon k)) *
        ((a + windowStart k j) / (a + windowStop k j))) ≤
      2 * R * (a + 1) ^ 2 * (√(horizon k) * windowStart k j / windowStop k j) := by
  have hN : (1 : ℝ) ≤ horizon k := by exact_mod_cast horizon_pos k
  have hA : (1 : ℝ) ≤ windowStart k j := by exact_mod_cast windowStart_pos k j
  have hB : (1 : ℝ) ≤ windowStop k j := by exact_mod_cast windowStop_pos k j
  set N := (horizon k : ℝ)
  set A := (windowStart k j : ℝ)
  set B := (windowStop k j : ℝ)
  have hs : 0 < √N := Real.sqrt_pos.2 (by linarith)
  have h1 : (a + N) / √N ≤ (a + 1) * √N := by
    rw [div_le_iff₀ hs, mul_assoc, Real.mul_self_sqrt (by linarith)]
    nlinarith
  have h2 : (a + A) / (a + B) ≤ (a + 1) * A / B := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h3 : a * B ≤ a * A * B := by
      have := mul_le_mul_of_nonneg_left hA (mul_nonneg ha (by linarith : 0 ≤ B))
      linarith
    have h4 : 0 ≤ (a + 1) * A * a := by positivity
    linarith
  calc 2 * (R * ((a + N) / √N) * ((a + A) / (a + B)))
      ≤ 2 * (R * ((a + 1) * √N) * ((a + 1) * A / B)) := by gcongr
    _ = 2 * R * (a + 1) ^ 2 * (√N * A / B) := by ring

 
theorem sqrt_horizon_mul_sqrt_windowStart_div {k j : ℕ} (hj : j ≤ k) :
    √(horizon k) * √(windowStart k j) / windowStop k j = (√(2 ^ (k * 4 ^ j)))⁻¹ := by
  have hB : (0 : ℝ) < windowStop k j := by exact_mod_cast windowStop_pos k j
  have h1 : (windowStart k j : ℝ) * 2 ^ (3 * (k * 4 ^ j)) = horizon k := by
    exact_mod_cast windowStart_mul hj
  have h2 : (windowStop k j : ℝ) * 2 ^ (k * 4 ^ j) = horizon k := by
    exact_mod_cast windowStop_mul hj
  set ρ : ℝ := 2 ^ (k * 4 ^ j) with hρ
  have hρ0 : 0 < ρ := by positivity
  have h3 : (2 : ℝ) ^ (3 * (k * 4 ^ j)) = ρ ^ 3 := by rw [hρ, ← pow_mul, mul_comm 3]
  rw [h3, ← h2] at h1
  have h4 : (windowStart k j : ℝ) = windowStop k j / ρ ^ 2 := by
    rw [eq_div_iff (by positivity)]
    have h5 : ((windowStart k j : ℝ) * ρ ^ 2 - windowStop k j) * ρ = 0 := by linear_combination h1
    have h6 := (mul_eq_zero.1 h5).resolve_right hρ0.ne'
    linarith
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← h2, h4, div_eq_iff hB.ne',
    show (windowStop k j : ℝ) * ρ * (windowStop k j / ρ ^ 2) = windowStop k j ^ 2 / ρ by
      field_simp, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hB.le]
  ring

 
theorem measureReal_inter_windowForecast_near_le (hR : 0 ≤ R) {k : ℕ} {G : Set (ℕ → Bool)}
    (hG : MeasurableSet[observedField k] G) {j : ℕ} (hj : j ∈ Icc 1 (k + 1)) :
    coinLaw.real (G ∩ windowIndex (k + 1) ⁻¹' {j} ∩
        {ω | √(horizon (k + 1)) * |windowForecast ha (horizon (k + 1)) ω - 1 / 2| ≤ R}) ≤
      coinLaw.real (G ∩ windowIndex (k + 1) ⁻¹' {j}) *
        (√2 * (2 * R * (a + 1) ^ 2 + 1) * ((√(windowStart (k + 1) j))⁻¹ +
          (√(2 ^ ((k + 1) * 4 ^ j)))⁻¹)) := by
  have hj2 := (mem_Icc.1 hj).2
  set L := 2 * (R * ((a + horizon (k + 1)) / √(horizon (k + 1))) *
    ((a + windowStart (k + 1) j) / (a + windowStop (k + 1) j))) with hL
  have hL0 : 0 ≤ L := by positivity
  set v : (ℕ → Bool) → ℝ := fun ω => (a + horizon k) * (windowForecast ha (horizon k) ω - 1 / 2) +
    (a + windowStart (k + 1) j) / (a + windowStop (k + 1) j) *
      coinSum (Ico (windowStop (k + 1) j) (horizon (k + 1))) ω with hv
  set u : (ℕ → Bool) → ℝ := fun ω =>
    ((windowStart (k + 1) j - horizon k : ℕ) : ℝ) / 2 - v ω - L / 2 with hu
  have hudep : DependsOn u (observedIndices k j : Set ℕ) := fun ω ω' h => by
    have h2 : windowForecast ha (horizon k) ω = windowForecast ha (horizon k) ω' :=
      dependsOn_windowForecast ha _ fun i hi =>
        h i (mem_coe.2 (mem_union_left _ (mem_coe.1 hi)))
    have h3 : coinSum (Ico (windowStop (k + 1) j) (horizon (k + 1))) ω =
        coinSum (Ico (windowStop (k + 1) j) (horizon (k + 1))) ω' :=
      sum_congr rfl fun i hi => by rw [h i (mem_coe.2 (mem_union_right _ hi))]
    simp only [hu, hv, h2, h3]
  have hsub : G ∩ windowIndex (k + 1) ⁻¹' {j} ∩
      {ω | √(horizon (k + 1)) * |windowForecast ha (horizon (k + 1)) ω - 1 / 2| ≤ R} ⊆
        {ω | ω ∈ G ∩ windowIndex (k + 1) ⁻¹' {j} ∧
          u ω ≤ coinCount (Ico (horizon k) (windowStart (k + 1) j)) ω ∧
            (coinCount (Ico (horizon k) (windowStart (k + 1) j)) ω : ℝ) ≤ u ω + L} := by
    rintro ω ⟨h1, h2⟩
    have h3 := (windowForecast_near_iff ha k h1.2).1 h2
    rw [coinSum_eq, Nat.card_Ico, abs_le] at h3
    have h4 : L / 2 = R * ((a + horizon (k + 1)) / √(horizon (k + 1))) *
        ((a + windowStart (k + 1) j) / (a + windowStop (k + 1) j)) := by
      rw [hL]
      ring
    rw [← h4] at h3
    refine ⟨h1, ?_, ?_⟩
    · simp only [hu, hv]
      linarith [h3.1]
    · simp only [hu, hv]
      linarith [h3.2]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_inter_coinCount_le
    disjoint_observedIndices hL0 (measurableSet_observedField_iff.1 hG j hj) hudep).trans
      (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg))
  have hA : (0 : ℝ) < windowStart (k + 1) j := by exact_mod_cast windowStart_pos (k + 1) j
  have hsA : 0 < √(windowStart (k + 1) j : ℝ) := Real.sqrt_pos.2 hA
  have hB : (0 : ℝ) < windowStop (k + 1) j := by exact_mod_cast windowStop_pos (k + 1) j
  have h1 := intervalLength_le ha hR (k + 1) j
  have h2 : √(horizon (k + 1)) * windowStart (k + 1) j / windowStop (k + 1) j *
      (√(windowStart (k + 1) j : ℝ))⁻¹ = (√(2 ^ ((k + 1) * 4 ^ j)))⁻¹ := by
    rw [← sqrt_horizon_mul_sqrt_windowStart_div hj2]
    have h3 : (windowStart (k + 1) j : ℝ) = √(windowStart (k + 1) j) * √(windowStart (k + 1) j) :=
      (Real.mul_self_sqrt hA.le).symm
    conv_lhs => rw [h3]
    rw [Real.sqrt_mul_self hsA.le]
    field_simp
  rw [Nat.card_Ico, div_eq_mul_inv]
  have h4 : 0 ≤ 2 * R * (a + 1) ^ 2 := by positivity
  have h5 : 0 ≤ (√(windowStart (k + 1) j : ℝ))⁻¹ := by positivity
  have h6 : 0 ≤ (√((2 : ℝ) ^ ((k + 1) * 4 ^ j)))⁻¹ := by positivity
  calc (L + 1) * (√(((windowStart (k + 1) j - horizon k : ℕ) : ℝ) + 1))⁻¹
      ≤ (2 * R * (a + 1) ^ 2 * (√(horizon (k + 1)) * windowStart (k + 1) j /
          windowStop (k + 1) j) + 1) * (√2 * (√(windowStart (k + 1) j : ℝ))⁻¹) :=
        mul_le_mul (by linarith) (inv_sqrt_gap_le hj2) (by positivity) (by positivity)
    _ = √2 * (2 * R * (a + 1) ^ 2 * (√(horizon (k + 1)) * windowStart (k + 1) j /
          windowStop (k + 1) j * (√(windowStart (k + 1) j : ℝ))⁻¹) +
            (√(windowStart (k + 1) j : ℝ))⁻¹) := by ring
    _ = √2 * (2 * R * (a + 1) ^ 2 * (√(2 ^ ((k + 1) * 4 ^ j)))⁻¹ +
          (√(windowStart (k + 1) j : ℝ))⁻¹) := by rw [h2]
    _ ≤ √2 * ((2 * R * (a + 1) ^ 2 + 1) * ((√(windowStart (k + 1) j))⁻¹ +
          (√(2 ^ ((k + 1) * 4 ^ j)))⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
        linarith [mul_nonneg h4 h5]
    _ = _ := by ring

end Interval

section Display

variable {a : ℝ} (ha : 0 ≤ a) {R : ℝ}

 
def nearHalf (R : ℝ) (k : ℕ) : Set (ℕ → Bool) :=
  {ω | √(horizon (k + 1)) * |windowForecast ha (horizon (k + 1)) ω - 1 / 2| ≤ R}

theorem measurableSet_nearHalf (R : ℝ) (k : ℕ) : MeasurableSet (nearHalf ha R k) :=
  measurableSet_of_dependsOn (s := range (horizon (k + 1))) fun _ _ h => by
    rw [dependsOn_windowForecast ha _ h]



theorem condProb_windowForecast_near_le (hR : 0 ≤ R) (k : ℕ) : ∀ᵐ ω ∂coinLaw,
    (coinLaw⟦nearHalf ha R k|observedField k⟧) ω ≤ √2 * (2 * R * (a + 1) ^ 2 + 1) *
      ((√(windowStart (k + 1) (windowIndex (k + 1) ω)))⁻¹ +
        (√(2 ^ ((k + 1) * 4 ^ windowIndex (k + 1) ω)))⁻¹) :=
  condProb_le_of_index (observedField_le k) (measurable_windowIndex_observedField k)
    (s := Icc 1 (k + 1)) (fun ω => mem_Icc.2 ⟨one_le_windowIndex _ _,
      windowIndex_le (Nat.le_add_left 1 k) ω⟩) (measurableSet_nearHalf ha R k)
    (β := fun j => √2 * (2 * R * (a + 1) ^ 2 + 1) *
      ((√(windowStart (k + 1) j))⁻¹ + (√(2 ^ ((k + 1) * 4 ^ j)))⁻¹))
    fun _ hG _ hj => measureReal_inter_windowForecast_near_le ha hR hG hj



theorem windowBound_le {k j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ k) :
    (√(windowStart k j))⁻¹ + (√(2 ^ (k * 4 ^ j)))⁻¹ ≤ 2 * (1 / 2) ^ k := by
  have h2 : (2 : ℝ) ^ k ≤ √(windowStart k j) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul, mul_comm, pow_mul]
    have h3 : ((4 ^ k : ℕ) : ℝ) ≤ windowStart k j := by exact_mod_cast four_pow_le_windowStart hj
    push_cast at h3
    norm_num
    exact h3
  have h3 : (2 : ℝ) ^ k ≤ √(2 ^ (k * 4 ^ j)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    refine pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left k ?_)
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : (0 : ℝ) < 2 ^ k := by positivity
  have h5 : ((1 : ℝ) / 2) ^ k = (2 ^ k)⁻¹ := by rw [one_div, inv_pow]
  rw [h5, two_mul]
  exact add_le_add (inv_anti₀ h4 h2) (inv_anti₀ h4 h3)



theorem condProb_windowForecast_near_le_uniform (hR : 0 ≤ R) (k : ℕ) : ∀ᵐ ω ∂coinLaw,
    (coinLaw⟦nearHalf ha R k|observedField k⟧) ω ≤
      √2 * (2 * R * (a + 1) ^ 2 + 1) * (2 * (1 / 2) ^ (k + 1)) := by
  filter_upwards [condProb_windowForecast_near_le ha hR k] with ω hω
  exact hω.trans (mul_le_mul_of_nonneg_left (windowBound_le (one_le_windowIndex _ _)
    (windowIndex_le (Nat.le_add_left 1 k) ω)) (by positivity))

theorem tendsto_uniformBound (C : ℝ) :
    Tendsto (fun k : ℕ => C * (2 * (1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 0) := by
  have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul 2).const_mul C
  rwa [mul_zero, mul_zero] at h

 
theorem ae_tendsto_condProb_windowForecast_near (hR : 0 ≤ R) : ∀ᵐ ω ∂coinLaw,
    Tendsto (fun k => (coinLaw⟦nearHalf ha R k|observedField k⟧) ω) atTop (𝓝 0) := by
  have h1 (k : ℕ) : ∀ᵐ ω ∂coinLaw, 0 ≤ (coinLaw⟦nearHalf ha R k|observedField k⟧) ω :=
    condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  filter_upwards [ae_all_iff.2 h1,
    ae_all_iff.2 fun k => condProb_windowForecast_near_le_uniform ha hR k] with ω h2 h3
  exact squeeze_zero h2 h3 (tendsto_uniformBound _)

 
theorem measureReal_nearHalf_eq (R : ℝ) (k : ℕ) : coinLaw.real (nearHalf ha R k) =
    ∫ ω, (coinLaw⟦nearHalf ha R k|observedField k⟧) ω ∂coinLaw := by
  rw [integral_condExp (observedField_le k), integral_indicator_const _
    (measurableSet_nearHalf ha R k), smul_eq_mul, mul_one]




theorem tendsto_measureReal_nearHalf (hR : 0 ≤ R) :
    Tendsto (fun k => coinLaw.real (nearHalf ha R k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_)
    (tendsto_uniformBound (√2 * (2 * R * (a + 1) ^ 2 + 1)))
  rw [measureReal_nearHalf_eq]
  refine (integral_mono_ae integrable_condExp (integrable_const _)
    (condProb_windowForecast_near_le_uniform ha hR k)).trans (le_of_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

end Display

end CovarianceLoss.PrintedSteps
