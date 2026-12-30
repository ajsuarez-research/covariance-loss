import CovarianceLoss.Interior.ContinuationMoments
import CovarianceLoss.Interior.ContrastRule











namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

variable {a : ℝ} (ha : 0 ≤ a) (q₀ : Measure (Fin 3)) [IsProbabilityMeasure q₀]
  (hq₀ : 0 < q₀.real {1} + q₀.real {2}) (m : ℕ)

section Drift

 
theorem pathMean_firstState (n k : ℕ) (x : Fin n → Fin 3) (y : ℕ → Fin 3) :
    pathMean ((contrastRule ha q₀ hq₀ m).future n) firstState x k y =
      ((contrastRule ha q₀ hq₀ m).opinion (n + k)
        (samplePrefix (n + k) (joinedPath x y))).real {0} := by
  rw [pathMean, integral_firstState, samplePrefix_joinedPath]
  rfl

 
theorem abs_pathMean_sub_le {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 3) (y : ℕ → Fin 3) (k : ℕ) :
    |pathMean ((contrastRule ha q₀ hq₀ m).future n) firstState x k y -
      ((contrastRule ha q₀ hq₀ m).opinion n x).real {0}| ≤ k / (a + n) := by
  set R := contrastRule ha q₀ hq₀ m with hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < a + n := by linarith
  induction k with
  | zero =>
    rw [pathMean_firstState]
    have h : samplePrefix (n + 0) (joinedPath x y) = x := samplePrefix_joinedPath_self x y
    rw [Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero]
    exact congrArg (fun z => (R.opinion n z).real {0}) h
  | succ k ih =>
    have h1 := (R.harmonicSteps n).pathMean_step hs.le (measurable_of_countable firstState)
      abs_firstState_le x k y
    have h2 : |∫ z, firstState z ∂(R.futureSmoothing n k (withStart x k y, y k)) -
        pathMean (R.future n) firstState x k y| ≤ 1 := by
      rw [pathMean, integral_firstState, integral_firstState, abs_le]
      have h3 := measureReal_nonneg (μ := R.futureSmoothing n k (withStart x k y, y k)) (s := {0})
      have h4 := measureReal_le_one (μ := R.futureSmoothing n k (withStart x k y, y k)) (s := {0})
      have h5 := measureReal_nonneg (μ := R.future n k (withStart x k y)) (s := {0})
      have h6 := measureReal_le_one (μ := R.future n k (withStart x k y)) (s := {0})
      constructor <;> linarith
    have h3 : |pathMean (R.future n) firstState x (k + 1) y -
        pathMean (R.future n) firstState x k y| ≤ 1 / (a + n) := by
      rw [h1, abs_mul, abs_of_nonneg (by positivity), one_div]
      calc (a + n + k + 1)⁻¹ * _ ≤ (a + n + k + 1)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (a + n)⁻¹ := by
            rw [mul_one]
            exact inv_anti₀ hs (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have h4 := abs_sub_le (pathMean (R.future n) firstState x (k + 1) y)
      (pathMean (R.future n) firstState x k y) ((R.opinion n x).real {0})
    refine h4.trans ((add_le_add h3 ih).trans_eq ?_)
    push_cast
    ring

end Drift

section Test

 
theorem sum_testWindow {n : ℕ} (φ : Fin 3 → ℝ) (x : Fin n → Fin 3) (y : ℕ → Fin 3) :
    ∑ i ∈ Ico n (testStop n), φ (joinedPath x y i) = ∑ i ∈ range (testLength n), φ (y i) := by
  rw [sum_Ico_eq_sum_range, testStop, Nat.add_sub_cancel_left]
  exact sum_congr rfl fun i _ => by rw [joinedPath_tail]

theorem blockCount_eq_sum (s : Finset ℕ) (ω : ℕ → Fin 3) :
    (blockCount s ω : ℝ) = ∑ i ∈ s, (1 - firstState (ω i)) := by
  rw [blockCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [firstState]
  split_ifs <;> simp_all



theorem measureReal_not_testPasses_le {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 3) {g : ℝ} (hg : 0 < g)
    (hx : ((contrastRule ha q₀ hq₀ m).opinion n x).real {0} + testLength n / (a + n) ≤ 1 - g) :
    (continuation ((contrastRule ha q₀ hq₀ m).future n) x).real
      {y | ¬ TestPasses (splitShare q₀) n (joinedPath x y)} ≤
        32 / g ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
  set R := contrastRule ha q₀ hq₀ m with hR
  set μ := continuation (R.future n) x with hμ
  set π := splitShare q₀ with hπ
  set L := testLength n with hL
  set θ := (n : ℝ) ^ (-(1 / 4) : ℝ) with hθ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) < L := by exact_mod_cast testLength_pos hn
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hn0 _
  have hs : 0 < a + n := by linarith
  have hb : 0 < g * L / 2 := by positivity
  have hξ (y : ℕ → Fin 3) : residualSum (R.future n) x (splitScore π) L y =
      ∑ i ∈ range L, splitScore π (y i) := by
    refine sum_congr rfl fun i _ => ?_
    have h : ∫ z, splitScore π z ∂(R.future n i (withStart x i y)) = 0 :=
      integral_splitScore_opinion ha q₀ hq₀ m (n + i) _
    rw [h, sub_zero]
  have hN (y : ℕ → Fin 3) : g * L - residualSum (R.future n) x firstState L y ≤
      ∑ i ∈ range L, (1 - firstState (y i)) := by
    have h1 (i : ℕ) (hi : i ∈ range L) :
        ∫ z, firstState z ∂(R.future n i (withStart x i y)) ≤ 1 - g := by
      have h2 := (abs_le.1 (abs_pathMean_sub_le ha q₀ hq₀ m hn x y i)).2
      have h3 : (i : ℝ) / (a + n) ≤ L / (a + n) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.1 hi).le) hs.le
      rw [pathMean] at h2
      linarith
    have h2 : ∑ i ∈ range L, ∫ z, firstState z ∂(R.future n i (withStart x i y)) ≤
        L * (1 - g) := by
      refine (sum_le_sum h1).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [residualSum, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith
  have hsub : {y | ¬ TestPasses π n (joinedPath x y)} ⊆
      {y | g * L / 2 ≤ ‖residualSum (R.future n) x firstState L y‖} ∪
        {y | θ * (g * L / 2) ≤ ‖residualSum (R.future n) x (splitScore π) L y‖} := by
    intro y hy
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le,
      Real.norm_eq_abs, Real.norm_eq_abs] at hcon
    refine hy (testPasses_of_score hb ?_ ?_)
    · rw [blockCount_eq_sum, sum_testWindow fun z => 1 - firstState z]
      have h1 := hN y
      have h2 := (abs_lt.1 hcon.1).2
      linarith
    · rw [sum_testWindow, ← hL, ← hξ]
      exact hcon.2.le
  have hsm {Φ : Fin 3 → ℝ} : StronglyMeasurable Φ := .of_discrete
  have h1 := measureReal_le_norm_residualSum (R.future n) x (Φ := firstState) hsm
    (fun y => (Real.norm_eq_abs _).trans_le (abs_firstState_le y)) hb L
  have h2 := measureReal_le_norm_residualSum (R.future n) x (Φ := splitScore π) hsm
    (fun y => (Real.norm_eq_abs _).trans_le (abs_splitScore_le (splitShare_mem q₀) y))
      (mul_pos hθ0 hb) L
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have h3 : 1 ≤ θ ^ 3 * L := by
    have h4 : θ ^ 3 * (n : ℝ) ^ (3 / 4 : ℝ) = 1 := by
      rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      norm_num
    rw [← h4]
    exact mul_le_mul_of_nonneg_left (rpow_le_testLength n) (by positivity)
  have h4 : (L : ℝ) * (2 * 1) ^ 2 / (g * L / 2) ^ 2 = 16 / g ^ 2 * (1 / L) := by
    field_simp
    ring
  have h5 : (L : ℝ) * (2 * 1) ^ 2 / (θ * (g * L / 2)) ^ 2 = 16 / g ^ 2 * (1 / (θ ^ 2 * L)) := by
    field_simp
    ring
  have h6 : 1 / (θ ^ 2 * L) ≤ θ := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ θ ^ 3 * L := h3
      _ = θ * (θ ^ 2 * L) := by ring
  have h7 : 1 / (L : ℝ) ≤ θ := by
    refine le_trans ?_ h6
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_of_le_one_left hL0.le (pow_le_one₀ hθ0.le hθ1)
  rw [h4, h5, ← mul_add]
  calc 16 / g ^ 2 * (1 / (L : ℝ) + 1 / (θ ^ 2 * L)) ≤ 16 / g ^ 2 * (θ + θ) :=
        mul_le_mul_of_nonneg_left (add_le_add h7 h6) (by positivity)
    _ = 32 / g ^ 2 * θ := by ring

end Test

section Variance

 
theorem sum_ite_inv_sq_le {s : ℝ} (hs : 0 < s) (N M : ℕ) :
    ∑ j ∈ range M, (if N ≤ j then ((s + j + 1) ^ 2)⁻¹ else 0) ≤ (s + N)⁻¹ := by
  have h1 : {j ∈ range M | N ≤ j} = Ico N M := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have h2 := sum_inv_sq_le (show 0 < s + N by positivity) (M - N)
  rw [← sum_filter, h1, sum_Ico_eq_sum_range]
  refine le_trans (sum_congr rfl fun i _ => ?_).le (h2.trans (sub_le_self _ (by positivity)))
  rw [Nat.cast_add, ← add_assoc]

 
theorem measurableSet_not_testRefreshes {n : ℕ} (x : Fin n → Fin 3) (π : ℝ) (j : ℕ) :
    MeasurableSet[futureFiltration (Fin 3) x j]
      {y | ¬ TestRefreshes π m (n + j) (joinedPath x y)} := by
  have h1 : MeasurableSet ((fun z : History (Fin n → Fin 3) (Fin 3) j => Fin.append z.1 z.2) ⁻¹'
      (refreshSet π m (n + j))ᶜ) :=
    measurable_fin_append n j (Set.to_countable (refreshSet π m (n + j))ᶜ).measurableSet
  refine ⟨_, h1, Set.ext fun y => ?_⟩
  change Fin.append x (fun i : Fin j => y i) ∉ refreshSet π m (n + j) ↔
    ¬ TestRefreshes π m (n + j) (joinedPath x y)
  rw [← samplePrefix_joinedPath, samplePrefix_mem_refreshSet]




theorem integral_sq_pathTerminal_le (hm : 3 ≤ m) {n k : ℕ} (hn : testStart m k = n)
    (x : Fin n → Fin 3) :
    ∫ y, (pathTerminal ((contrastRule ha q₀ hq₀ m).future n) firstState x y -
        ((contrastRule ha q₀ hq₀ m).opinion n x).real {0}) ^ 2
          ∂(continuation ((contrastRule ha q₀ hq₀ m).future n) x) ≤
      1 / 4 * (testLength n / (a + n) ^ 2 + (a + refreshStop n)⁻¹ + (a + testStop n)⁻¹ *
        (continuation ((contrastRule ha q₀ hq₀ m).future n) x).real
          {y | ¬ TestPasses (splitShare q₀) n (joinedPath x y)}) := by
  set R := contrastRule ha q₀ hq₀ m with hR
  set μ := continuation (R.future n) x with hμ
  set π := splitShare q₀ with hπ
  set δ := μ.real {y | ¬ TestPasses π n (joinedPath x y)} with hδ
  set L := testLength n with hL
  have hn3 : 3 ≤ n := hn ▸ three_le_testStart hm k
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < a + n := by linarith
  have hf : Measurable firstState := measurable_of_countable _
  have hP := (R.harmonicSteps n).harmonicPath hs.le hf abs_firstState_le x
  have hc : ∫ y, firstState y ∂(R.future n 0 (start x)) = (R.opinion n x).real {0} := by
    rw [R.future_zero, integral_firstState]
  rw [← hc]
  refine integral_sq_terminal_sub_le (C := 1 / 4)
    (A := fun j => {y | ¬ TestRefreshes π m (n + j) (joinedPath x y)}) hP hs
    ((R.harmonicSteps n).ae_tendsto_pathTerminal hs.le hf abs_firstState_le x)
    (fun j => ae_of_all _ fun y => ?_) (measurableSet_not_testRefreshes m x π)
    (fun j => ae_of_all _ fun y hy => ?_) fun M => ?_
  · simp only [firstState_sq]
    nlinarith [sq_nonneg (pathMean (R.future n) firstState x j y - 1 / 2)]
  · have hy' : TestRefreshes π m (n + j) (joinedPath x y) := by
      by_contra h
      exact hy h
    have h1 := (R.harmonicSteps n).pathMean_step hs.le hf abs_firstState_le x j y
    have h2 : R.futureSmoothing n j (withStart x j y, y j) = R.future n j (withStart x j y) := by
      have h3 := contrastRule_smoothing_of_refreshes ha q₀ hq₀ m hy' (y j)
      rw [samplePrefix_joinedPath] at h3
      exact h3
    rw [h2] at h1
    have h4 : ∫ z, firstState z ∂(R.future n j (withStart x j y)) =
      pathMean (R.future n) firstState x j y := rfl
    rw [h4, sub_self, mul_zero, sub_eq_zero] at h1
    exact h1
  · have hδ0 : 0 ≤ δ := measureReal_nonneg
    have hb (j : ℕ) : μ.real {y | ¬ TestRefreshes π m (n + j) (joinedPath x y)} ≤
        (if j < L then 1 else 0) + δ * (if L ≤ j then 1 else 0) +
          (if L + n ^ 2 ≤ j then 1 else 0) := by
      by_cases h1 : j < L
      · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      · by_cases h2 : L + n ^ 2 ≤ j
        · rw [ite_eq_right h1, ite_eq_left (by omega), ite_eq_left h2]
          linarith [measureReal_le_one (μ := μ)
            (s := {y | ¬ TestRefreshes π m (n + j) (joinedPath x y)})]
        · rw [ite_eq_right h1, ite_eq_left (by omega), ite_eq_right h2, zero_add, add_zero, mul_one]
          refine le_of_eq (congrArg μ.real (Set.ext fun y => not_congr ?_))
          subst hn
          refine testRefreshes_iff hm ?_ ?_
          · rw [testStop]
            omega
          · rw [refreshStop, testStop]
            omega
    have hg (j : ℕ) : 0 ≤ ((a + n + j + 1) ^ 2)⁻¹ := by positivity
    have h1 : ∑ j ∈ range M, (if j < L then ((a + n + j + 1) ^ 2)⁻¹ else 0) ≤
        L / (a + n) ^ 2 := by
      rw [← sum_filter]
      have h2 : ∀ j ∈ {j ∈ range M | j < L}, ((a + n + j + 1) ^ 2)⁻¹ ≤ ((a + n) ^ 2)⁻¹ :=
        fun j _ => inv_anti₀ (by positivity) (pow_le_pow_left₀ hs.le
          (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) 2)
      refine (sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 : #{j ∈ range M | j < L} ≤ #(range L) :=
        card_le_card fun j hj => mem_range.2 (mem_filter.1 hj).2
      rw [card_range] at h3
      exact_mod_cast h3
    have h2 := sum_ite_inv_sq_le hs L M
    have h3 := sum_ite_inv_sq_le hs (L + n ^ 2) M
    have h4 : a + n + (L : ℝ) = a + testStop n := by
      rw [testStop]
      push_cast
      ring
    have h5 : a + n + ((L + n ^ 2 : ℕ) : ℝ) = a + refreshStop n := by
      rw [refreshStop, testStop]
      push_cast
      ring
    rw [h4] at h2
    rw [h5] at h3
    calc ∑ j ∈ range M, 1 / 4 * μ.real {y | ¬ TestRefreshes π m (n + j) (joinedPath x y)} /
          (a + n + j + 1) ^ 2
        ≤ ∑ j ∈ range M, 1 / 4 * ((if j < L then ((a + n + j + 1) ^ 2)⁻¹ else 0) +
            δ * (if L ≤ j then ((a + n + j + 1) ^ 2)⁻¹ else 0) +
              (if L + n ^ 2 ≤ j then ((a + n + j + 1) ^ 2)⁻¹ else 0)) := by
          refine sum_le_sum fun j _ => ?_
          rw [mul_div_assoc, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (mul_le_mul_of_nonneg_right (hb j) (hg j)).trans_eq ?_
          split_ifs <;> ring
      _ = 1 / 4 * (∑ j ∈ range M, (if j < L then ((a + n + j + 1) ^ 2)⁻¹ else 0) +
            δ * ∑ j ∈ range M, (if L ≤ j then ((a + n + j + 1) ^ 2)⁻¹ else 0) +
              ∑ j ∈ range M, (if L + n ^ 2 ≤ j then ((a + n + j + 1) ^ 2)⁻¹ else 0)) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, mul_sum]
      _ ≤ 1 / 4 * (L / (a + n) ^ 2 + δ * (a + testStop n)⁻¹ + (a + refreshStop n)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hδ0)) h3) (by norm_num)
      _ = _ := by ring

end Variance

end CovarianceLoss.Interior
