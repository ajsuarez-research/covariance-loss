import CovarianceLoss.Interior.PathSteps
import CovarianceLoss.Interior.RefreshWindows
import CovarianceLoss.Interior.Tracking
import CovarianceLoss.Intervention.PolicyRule
import CovarianceLoss.SpectralCollapse.ScalarInterval













namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.Intervention
open scoped ENNReal Topology

section Rule

open Classical in
 
noncomputable def windowWeights : Weights Bool where
  toFun i x := if Refreshes i (joinedPath x fun _ => false) then 1 else 0
  measurable _ := measurable_of_countable _
  nonneg i x := by split_ifs <;> norm_num
  le_one i x := by split_ifs <;> norm_num

open Classical in
theorem windowWeights_samplePrefix (i : ℕ) (ω : ℕ → Bool) :
    windowWeights.toFun i (samplePrefix i ω) = if Refreshes i ω then 1 else 0 := by
  have h : Refreshes i (joinedPath (samplePrefix i ω) fun _ => false) = Refreshes i ω :=
    dependsOn_refreshes i fun m hm => by
      simp [joinedPath, samplePrefix, mem_range.1 (mem_coe.1 hm)]
  simp only [windowWeights, h]

variable {a : ℝ} (ha : 0 ≤ a)



noncomputable def windowRule : HarmonicRule Bool a :=
  (Policy.mix windowWeights Policy.refresh).rule fairCoin ha

 
theorem windowRule_smoothing_of_refreshes {i : ℕ} {ω : ℕ → Bool} (h : Refreshes i ω) (y : Bool) :
    (windowRule ha).smoothing i (samplePrefix i ω, y) =
      (windowRule ha).opinion i (samplePrefix i ω) := by
  refine (Policy.mixKernel_apply windowWeights Policy.refresh i _ (samplePrefix i ω) y).trans ?_
  rw [windowWeights_samplePrefix, ite_eq_left h, sub_self, ENNReal.ofReal_zero, zero_smul, zero_add,
    ENNReal.ofReal_one, one_smul]
  rfl

 
theorem windowRule_smoothing_of_not_refreshes {i : ℕ} {ω : ℕ → Bool} (h : ¬ Refreshes i ω)
    (y : Bool) : (windowRule ha).smoothing i (samplePrefix i ω, y) = Measure.dirac y := by
  refine (Policy.mixKernel_apply windowWeights Policy.refresh i _ (samplePrefix i ω) y).trans ?_
  rw [windowWeights_samplePrefix, ite_eq_right h, sub_zero, ENNReal.ofReal_zero, zero_smul,
    add_zero, ENNReal.ofReal_one, one_smul]

theorem displacement_windowRule_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : Bool → H) {i : ℕ} {ω : ℕ → Bool} (h : ¬ Refreshes i ω) (y : Bool) :
    (windowRule ha).displacement Φ i (samplePrefix i ω) y = 0 := by
  rw [HarmonicRule.displacement, windowRule_smoothing_of_not_refreshes ha h, integral_dirac,
    sub_self]

 
noncomputable def windowForecast (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∫ y, coinValue y ∂((windowRule ha).opinion n (samplePrefix n ω))

theorem dependsOn_windowForecast (n : ℕ) :
    DependsOn (windowForecast ha n) (range n : Set ℕ) := fun ω ω' h => by
  have h1 : samplePrefix n ω = samplePrefix n ω' :=
    funext fun i => h i (mem_coe.2 (mem_range.2 i.2))
  rw [windowForecast, windowForecast, h1]




theorem windowForecast_horizon (k : ℕ) (ω : ℕ → Bool) {j : ℕ} (hj : windowIndex (k + 1) ω = j) :
    (a + horizon (k + 1)) * (windowForecast ha (horizon (k + 1)) ω - 1 / 2) =
      (a + windowStop (k + 1) j) / (a + windowStart (k + 1) j) *
          ((a + horizon k) * (windowForecast ha (horizon k) ω - 1 / 2) +
            coinSum (Ico (horizon k) (windowStart (k + 1) j)) ω) +
        coinSum (Ico (windowStop (k + 1) j) (horizon (k + 1))) ω := by
  have hJ : j ≤ k + 1 := hj ▸ windowIndex_le (Nat.le_add_left 1 k) ω
  have h1 : horizon k ≤ windowStart (k + 1) j := (horizon_lt_windowStart hJ).le
  have h2 := windowStart_le_windowStop (k + 1) j
  have h3 := windowStop_le_horizon (k + 1) j
  have hm : StronglyMeasurable coinValue := (measurable_of_countable _).stronglyMeasurable
  have hr {i : ℕ} (h4 : horizon k ≤ i) (h5 : i < horizon (k + 1)) :
      Refreshes i ω ↔ windowStart (k + 1) j ≤ i ∧ i < windowStop (k + 1) j := by
    rw [refreshes_iff h4 h5, hj]
  have e1 := smul_opinion_sub_of_keep (R := windowRule ha) ha hm abs_coinValue_le (1 / 2) ω h1
    fun i hi hin => by
      have h4 : ¬ Refreshes i ω := fun h => by
        have := (hr hi (by omega)).1 h
        omega
      rw [windowRule_smoothing_of_not_refreshes ha h4, integral_dirac]
  have e2 := opinion_eq_of_refresh (R := windowRule ha) ha hm abs_coinValue_le ω h2
    fun i hi hin => by
      rw [windowRule_smoothing_of_refreshes ha ((hr (by omega) (by omega)).2 ⟨hi, hin⟩)]
  have e3 := smul_opinion_sub_of_keep (R := windowRule ha) ha hm abs_coinValue_le (1 / 2) ω h3
    fun i hi hin => by
      have h4 : ¬ Refreshes i ω := fun h => by
        have := (hr (by omega) hin).1 h
        omega
      rw [windowRule_smoothing_of_not_refreshes ha h4, integral_dirac]
  rw [smul_eq_mul, smul_eq_mul] at e1 e3
  rw [e2] at e3
  have hA : (0 : ℝ) < a + windowStart (k + 1) j := by
    have : (0 : ℝ) < windowStart (k + 1) j := by exact_mod_cast windowStart_pos _ _
    linarith
  rw [windowForecast, windowForecast, e3, coinSum, coinSum, ← e1]
  field_simp

end Rule

section Spread

 
theorem window_bound {a M s t b n : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) {K : ℕ} (hs : 1 ≤ s)
    (ht : 2 ^ K ≤ t) (hb : s * t * 4 ^ K ≤ b) (hn : 2 * n ≤ t ^ 2) :
    (2 * (M * (a + s ^ 2) / s / ((a + b) / (a + t ^ 2))) + 1) / √(t ^ 2 - n + 1) ≤
      2 * (2 * M * (a + 1) ^ 2 + 1) * (1 / 2) ^ K := by
  have hs0 : 0 < s := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ one_le_two).trans ht
  have ht0 : 0 < t := by linarith
  have h4 : (0 : ℝ) < 4 ^ K := by positivity
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h1 : M * (a + s ^ 2) / s ≤ M * (a + 1) * s := by
    rw [div_le_iff₀ hs0]
    have h : a ≤ a * s ^ 2 := le_mul_of_one_le_right ha (one_le_pow₀ hs)
    nlinarith
  have h2 : (a + t ^ 2) / (a + b) ≤ (a + 1) * t ^ 2 / b := by
    rw [div_le_div_iff₀ (by linarith) hb0]
    have h : a ≤ a * t ^ 2 := le_mul_of_one_le_right ha (one_le_pow₀ ht1)
    have h' : (a + t ^ 2) * b ≤ (a + 1) * t ^ 2 * b :=
      mul_le_mul_of_nonneg_right (by linarith) hb0.le
    have h'' : 0 ≤ (a + 1) * t ^ 2 * a := by positivity
    linarith
  have h3 : M * (a + s ^ 2) / s / ((a + b) / (a + t ^ 2)) ≤ M * (a + 1) ^ 2 * t * (1 / 2) ^ K := by
    have h5 : s * t / b ≤ (4 ^ K)⁻¹ := by
      rw [div_le_iff₀ hb0, inv_mul_eq_div, le_div_iff₀ h4]
      exact hb
    have h6 : ((4 : ℝ) ^ K)⁻¹ ≤ (1 / 2) ^ K := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) K
    calc M * (a + s ^ 2) / s / ((a + b) / (a + t ^ 2))
        = M * (a + s ^ 2) / s * ((a + t ^ 2) / (a + b)) := by rw [div_div_eq_mul_div, mul_div_assoc]
      _ ≤ M * (a + 1) * s * ((a + 1) * t ^ 2 / b) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M * (a + 1) ^ 2 * t * (s * t / b) := by ring
      _ ≤ M * (a + 1) ^ 2 * t * (1 / 2) ^ K :=
          mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
  have h5 : t / 2 ≤ √(t ^ 2 - n + 1) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h6 : 1 ≤ t * (1 / 2) ^ K := by
    have h : (2 : ℝ) ^ K * (1 / 2) ^ K = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = 2 ^ K * (1 / 2) ^ K := h.symm
      _ ≤ t * (1 / 2) ^ K := mul_le_mul_of_nonneg_right ht (by positivity)
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h5)]
  calc 2 * (M * (a + s ^ 2) / s / ((a + b) / (a + t ^ 2))) + 1
      ≤ 2 * (M * (a + 1) ^ 2 * t * (1 / 2) ^ K) + t * (1 / 2) ^ K := by linarith
    _ = 2 * (2 * M * (a + 1) ^ 2 + 1) * (1 / 2) ^ K * (t / 2) := by ring
    _ ≤ 2 * (2 * M * (a + 1) ^ 2 + 1) * (1 / 2) ^ K * √(t ^ 2 - n + 1) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)

variable {a : ℝ} (ha : 0 ≤ a)



theorem measureReal_near_inter_index_le {M : ℝ} (hM : 0 ≤ M) (k : ℕ) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j ≤ k + 1) :
    coinLaw.real ({ω | √(horizon (k + 1)) * |windowForecast ha (horizon (k + 1)) ω - 1 / 2| ≤ M} ∩
        {ω | windowIndex (k + 1) ω = j}) ≤
      coinLaw.real {ω | windowIndex (k + 1) ω = j} *
        (2 * (2 * M * (a + 1) ^ 2 + 1) * (1 / 2) ^ (k + 1)) := by
  set N := horizon (k + 1) with hNdef
  set n := horizon k with hndef
  set A := windowStart (k + 1) j with hAdef
  set B := windowStop (k + 1) j with hBdef
  have hnA : n ≤ A := (horizon_lt_windowStart hj).le
  have hAB : A ≤ B := windowStart_le_windowStop _ _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast horizon_pos (k + 1)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast windowStart_pos (k + 1) j
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast windowStop_pos (k + 1) j
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  set c := (a + B) / (a + A) with hc
  have hc0 : 0 < c := by positivity
  set ε := M * (a + N) / √(N : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  set u : (ℕ → Bool) → ℝ := fun ω => ((A - n : ℕ) : ℝ) / 2 -
    (a + n) * (windowForecast ha n ω - 1 / 2) - (coinSum (Ico B N) ω + ε) / c with hu
  have hsub : {ω | √(N : ℝ) * |windowForecast ha N ω - 1 / 2| ≤ M} ∩
      {ω | windowIndex (k + 1) ω = j} ⊆ {ω | ω ∈ {ω | windowIndex (k + 1) ω = j} ∧
        u ω ≤ coinCount (Ico n A) ω ∧ (coinCount (Ico n A) ω : ℝ) ≤ u ω + 2 * (ε / c)} := by
    rintro ω ⟨h2, h3⟩
    have e := windowForecast_horizon ha k ω h3
    rw [coinSum_eq (Ico n A), Nat.card_Ico, ← hNdef, ← hndef, ← hAdef, ← hBdef, ← hc] at e
    have h4 : |(a + N) * (windowForecast ha N ω - 1 / 2)| ≤ ε := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a + N), hε, le_div_iff₀ hsN]
      have h5 := mul_le_mul_of_nonneg_left (show √(N : ℝ) * |windowForecast ha N ω - 1 / 2| ≤ M
        from h2) (by positivity : 0 ≤ a + N)
      linarith
    rw [e, abs_le] at h4
    have h5 : -(coinSum (Ico B N) ω + ε) / c ≤ (a + n) * (windowForecast ha n ω - 1 / 2) +
        (coinCount (Ico n A) ω - ((A - n : ℕ) : ℝ) / 2) := by
      rw [div_le_iff₀ hc0]
      linarith [h4.1]
    have h6 : (a + n) * (windowForecast ha n ω - 1 / 2) +
        (coinCount (Ico n A) ω - ((A - n : ℕ) : ℝ) / 2) ≤ (ε - coinSum (Ico B N) ω) / c := by
      rw [le_div_iff₀ hc0]
      linarith [h4.2]
    have h7 : -(coinSum (Ico B N) ω + ε) / c = -((coinSum (Ico B N) ω + ε) / c) := neg_div _ _
    have h8 : (ε - coinSum (Ico B N) ω) / c = 2 * (ε / c) - (coinSum (Ico B N) ω + ε) / c := by
      ring
    refine ⟨h3, ?_, ?_⟩
    · simp only [hu]
      linarith
    · simp only [hu]
      linarith
  have hkn : k + 1 ≤ n := succ_le_horizon k
  have hdep1 : DependsOn (· ∈ {ω | windowIndex (k + 1) ω = j})
      ((range n ∪ Ico B N : Finset ℕ) : Set ℕ) := fun ω ω' h => by
    have h2 : windowIndex (k + 1) ω = windowIndex (k + 1) ω' :=
      dependsOn_windowIndex (k + 1) fun m hm => h m (by
        have h3 := mem_range.1 (mem_coe.1 hm)
        exact mem_coe.2 (mem_union_left _ (mem_range.2 (by omega))))
    simp only [Set.mem_ofPred_eq, h2]
  have hdep2 : DependsOn u ((range n ∪ Ico B N : Finset ℕ) : Set ℕ) := fun ω ω' h => by
    have h2 : windowForecast ha n ω = windowForecast ha n ω' :=
      dependsOn_windowForecast ha n fun m hm => h m (mem_coe.2 (mem_union_left _ (mem_coe.1 hm)))
    have h3 : coinSum (Ico B N) ω = coinSum (Ico B N) ω' :=
      sum_congr rfl fun m hm => by rw [h m (mem_coe.2 (mem_union_right _ hm))]
    simp only [hu, h2, h3]
  have hdisj : Disjoint (range n ∪ Ico B N) (Ico n A) := by
    rw [disjoint_left]
    intro m hm hm'
    rw [mem_Ico] at hm'
    rcases mem_union.1 hm with h2 | h2
    · have := mem_range.1 h2
      omega
    · have := mem_Ico.1 h2
      omega
  have hmain := measureReal_inter_coinCount_le hdisj (L := 2 * (ε / c)) (by positivity) hdep1 hdep2
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hmain.trans
    (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg))
  have hNs : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by linarith)
  have hAs : √(A : ℝ) ^ 2 = A := Real.sq_sqrt (by linarith)
  have hb1 : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 hN1
  have hb2 : (2 : ℝ) ^ (k + 1) ≤ √A := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul, mul_comm, pow_mul]
    have h2 : ((4 ^ (k + 1) : ℕ) : ℝ) ≤ A := by exact_mod_cast four_pow_le_windowStart hj
    push_cast at h2
    norm_num
    exact h2
  have hb3 : √(N : ℝ) * √A * 4 ^ (k + 1) ≤ B := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, mul_pow, hNs, hAs, ← pow_mul, mul_comm (k + 1) 2]
    exact_mod_cast horizon_mul_windowStart_le h1 hj
  have hb4 : 2 * (n : ℝ) ≤ √(A : ℝ) ^ 2 := by
    rw [hAs]
    have h2 : n * 2 ^ (k + 1) ≤ A := horizon_mul_le_windowStart hj
    have h3 : n * 2 ≤ n * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left n (by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_left 2 (by positivity))
    have h4 : ((n * 2 : ℕ) : ℝ) ≤ A := by exact_mod_cast h3.trans h2
    push_cast at h4
    linarith
  have hfin := window_bound (K := k + 1) ha hM hb1 hb2 hb3 hb4
  rw [hNs, hAs] at hfin
  rw [Nat.card_Ico, Nat.cast_sub hnA]
  exact hfin



theorem measureReal_windowForecast_near_le {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    coinLaw.real {ω | √(horizon (k + 1)) * |windowForecast ha (horizon (k + 1)) ω - 1 / 2| ≤ M} ≤
      2 * (2 * M * (a + 1) ^ 2 + 1) * (1 / 2) ^ (k + 1) := by
  set S := {ω | √(horizon (k + 1)) * |windowForecast ha (horizon (k + 1)) ω - 1 / 2| ≤ M} with hS
  set β := 2 * (2 * M * (a + 1) ^ 2 + 1) * (1 / 2) ^ (k + 1) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have h1 : S ⊆ ⋃ j ∈ Icc 1 (k + 1), S ∩ {ω | windowIndex (k + 1) ω = j} := fun ω hω =>
    Set.mem_biUnion (x := windowIndex (k + 1) ω) (mem_coe.2 (mem_Icc.2
      ⟨one_le_windowIndex _ _, windowIndex_le (Nat.le_add_left 1 k) ω⟩)) ⟨hω, rfl⟩
  have h2 : ∑ j ∈ Icc 1 (k + 1), coinLaw.real {ω | windowIndex (k + 1) ω = j} ≤ 1 := by
    have h := sum_measureReal_preimage_singleton (μ := coinLaw) (Icc 1 (k + 1))
      (f := windowIndex (k + 1)) fun y _ =>
        measurable_windowIndex (k + 1) (measurableSet_singleton y)
    exact h.trans_le measureReal_le_one
  calc coinLaw.real S
      ≤ coinLaw.real (⋃ j ∈ Icc 1 (k + 1), S ∩ {ω | windowIndex (k + 1) ω = j}) :=
        measureReal_mono h1 (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Icc 1 (k + 1), coinLaw.real (S ∩ {ω | windowIndex (k + 1) ω = j}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Icc 1 (k + 1), coinLaw.real {ω | windowIndex (k + 1) ω = j} * β :=
        sum_le_sum fun j hj => measureReal_near_inter_index_le ha hM k (mem_Icc.1 hj).1
          (mem_Icc.1 hj).2
    _ = (∑ j ∈ Icc 1 (k + 1), coinLaw.real {ω | windowIndex (k + 1) ω = j}) * β :=
        (sum_mul _ _ _).symm
    _ ≤ 1 * β := mul_le_mul_of_nonneg_right h2 hβ0
    _ = β := one_mul β

 
theorem tendsto_measureReal_windowForecast_near (M : ℝ) :
    Tendsto (fun k => coinLaw.real
      {ω | √(horizon k) * |windowForecast ha (horizon k) ω - 1 / 2| ≤ M}) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun k : ℕ => 2 * (2 * max M 0 * (a + 1) ^ 2 + 1) * (1 / 2 : ℝ) ^ (k + 1)) atTop
      (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (2 * (2 * max M 0 * (a + 1) ^ 2 + 1))
    rwa [mul_zero] at h
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) h1
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
    (measureReal_windowForecast_near_le ha (le_max_right M 0) k)
  exact (show _ ≤ M from hω).trans (le_max_left M 0)

end Spread

end CovarianceLoss.Interior
