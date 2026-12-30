import CovarianceLoss.Interior.BinaryNecessity
import CovarianceLoss.Interior.Calibration












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.Intervention
open scoped ENNReal Topology

theorem fairCoin_real (b : Bool) : fairCoin.real {b} = 1 / 2 := by
  rw [measureReal_def, fairCoin_singleton]
  norm_num

section Weights

theorem measurable_windowWeights_samplePrefix (i : ℕ) :
    Measurable fun ω : ℕ → Bool => windowWeights.toFun i (samplePrefix i ω) :=
  (windowWeights.measurable i).comp (measurable_samplePrefix i)

theorem measurableSet_refreshes (i : ℕ) : MeasurableSet {ω | Refreshes i ω} := by
  classical
  have h : {ω | Refreshes i ω} = (fun ω => windowWeights.toFun i (samplePrefix i ω)) ⁻¹' {1} := by
    ext ω
    simp [windowWeights_samplePrefix]
  rw [h]
  exact measurable_windowWeights_samplePrefix i (measurableSet_singleton _)

theorem integrable_windowWeights (i : ℕ) :
    Integrable (fun ω => windowWeights.toFun i (samplePrefix i ω)) coinLaw :=
  Integrable.of_bound (measurable_windowWeights_samplePrefix i).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (windowWeights.nonneg i _)]
      exact windowWeights.le_one i _)

theorem integral_windowWeights (i : ℕ) :
    ∫ ω, windowWeights.toFun i (samplePrefix i ω) ∂coinLaw = coinLaw.real {ω | Refreshes i ω} := by
  classical
  rw [← integral_indicator_one (measurableSet_refreshes i)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [windowWeights_samplePrefix, Set.indicator_apply]

 
theorem tendsto_mean_windowWeights :
    Tendsto (fun n : ℕ => ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, windowWeights.toFun i (samplePrefix i ω)
      ∂coinLaw) atTop (𝓝 0) := by
  have h (n : ℕ) : ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, windowWeights.toFun i (samplePrefix i ω)
      ∂coinLaw = (n : ℝ)⁻¹ * ∑ i ∈ range n, coinLaw.real {ω | Refreshes i ω} := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_windowWeights i]
    simp only [integral_windowWeights]
  simp only [h]
  exact tendsto_measureReal_refreshes.cesaro

end Weights

section Conclusions

variable {a : ℝ} (ha : 0 ≤ a)

theorem windowForecast_eq_stateVec (n : ℕ) (ω : ℕ → Bool) :
    windowForecast ha n ω = (windowRule ha).stateVec n (samplePrefix n ω) true := by
  rw [windowForecast, integral_eq_sum_massVec]
  simp [coinValue]
  rfl

theorem kernelMatrix_windowRule {i : ℕ} {ω : ℕ → Bool} (h : ¬ Refreshes i ω) :
    (windowRule ha).kernelMatrix i (samplePrefix i ω) = 1 := by
  ext y z
  rw [HarmonicRule.kernelMatrix, windowRule_smoothing_of_not_refreshes ha h, Matrix.one_apply]
  by_cases hyz : y = z
  · simp [hyz, measureReal_def]
  · simp [hyz, measureReal_def]

 
theorem tendsto_measureReal_kernelMatrix_ne_one :
    Tendsto (fun i => coinLaw.real
      {ω | (windowRule ha).kernelMatrix i (samplePrefix i ω) ≠ 1}) atTop (𝓝 0) :=
  squeeze_zero (fun _ => measureReal_nonneg) (fun i => measureReal_mono (fun _ hω => by
    by_contra h
    exact hω (kernelMatrix_windowRule ha h)) (measure_ne_top _ _)) tendsto_measureReal_refreshes

theorem diagonalGap_windowRule_le (i : ℕ) (ω : ℕ → Bool) :
    diagonalGap (windowRule ha) i (samplePrefix i ω) ≤
      windowWeights.toFun i (samplePrefix i ω) := by
  classical
  rw [windowWeights_samplePrefix]
  split_ifs with h
  · exact diagonalGap_le_one _ _ _
  · rw [diagonalGap, kernelMatrix_windowRule ha h]
    simp

 
theorem tendsto_mean_diagonalGap :
    Tendsto (fun n : ℕ => ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n,
      diagonalGap (windowRule ha) i (samplePrefix i ω) ∂coinLaw) atTop (𝓝 0) := by
  have hi (i : ℕ) : Integrable
      (fun ω => diagonalGap (windowRule ha) i (samplePrefix i ω)) coinLaw :=
    Integrable.of_bound ((measurable_of_countable (diagonalGap (windowRule ha) i)).comp
      (measurable_samplePrefix i)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (diagonalGap_nonneg _ _ _)]
        exact diagonalGap_le_one _ _ _)
  refine squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg (by positivity)
    (sum_nonneg fun i _ => diagonalGap_nonneg _ _ _)) (fun n => ?_) tendsto_mean_windowWeights
  exact integral_mono ((integrable_finsetSum _ fun i _ => hi i).const_mul _)
    ((integrable_finsetSum _ fun i _ => integrable_windowWeights i).const_mul _) fun ω =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => diagonalGap_windowRule_le ha i ω)
        (by positivity)



theorem norm_displacement_windowRule_le (i : ℕ) (ω : ℕ → Bool) (y : Bool) :
    ‖(windowRule ha).displacement (coordinate Bool) i (samplePrefix i ω) y‖ ≤
      2 * windowWeights.toFun i (samplePrefix i ω) := by
  classical
  rw [windowWeights_samplePrefix]
  split_ifs with h
  · exact (windowRule ha).norm_displacement_le (fun y => (norm_coordinate y).le) i _ y
  · rw [displacement_windowRule_eq_zero ha _ h, norm_zero, mul_zero]

 
theorem converges_stateVec_windowRule : ConvergesInProbability fairCoin
    (fun n x => ‖(windowRule ha).stateVec n x - massVec fairCoin‖) 0 := by
  have hm : StronglyMeasurable (coordinate Bool) := .of_discrete
  have hB (y : Bool) : ‖coordinate Bool y‖ ≤ 1 := (norm_coordinate y).le
  rw [convergesInProbability_iff]
  have hc : Tendsto (fun n : ℕ => 2 * a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hY : TendstoInMeasure coinLaw (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      windowWeights.toFun i (samplePrefix i ω)) atTop 0 := by
    refine (tendstoInMeasure_zero_iff_integral (C := 1) (fun n =>
      ((Finset.measurable_fun_sum _ fun i _ =>
        measurable_windowWeights_samplePrefix i).const_mul _).aestronglyMeasurable)
      (fun n ω => mul_nonneg (by positivity) (sum_nonneg fun i _ => windowWeights.nonneg i _))
      fun n ω => ?_).2 tendsto_mean_windowWeights
    have h1 := sum_le_sum fun i (_ : i ∈ range n) => windowWeights.le_one i (samplePrefix i ω)
    rw [sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [inv_mul_le_iff₀ (by exact_mod_cast hn), mul_one]
      exact h1
  have hZ : TendstoInMeasure coinLaw (fun n ω => empiricalMean (coordinate Bool) n
      (samplePrefix n ω) - massVec fairCoin) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact ((measurable_of_countable (empiricalMean (coordinate Bool) n)).comp
        (measurable_samplePrefix n)).aestronglyMeasurable.sub aestronglyMeasurable_const
    · filter_upwards [empiricalFeature_iid fairCoin (Φ := coordinate Bool) hm.measurable
        .of_finite] with ω hω
      have h1 := hω.1.sub_const (massVec fairCoin)
      rw [integral_coordinate, sub_self] at h1
      refine h1.congr fun n => ?_
      rw [empiricalMean, sum_range]
      rfl
  have hY2 : TendstoInMeasure coinLaw (fun (n : ℕ) ω => 2 * ((n : ℝ)⁻¹ * ∑ i ∈ range n,
      windowWeights.toFun i (samplePrefix i ω))) atTop 0 :=
    tendstoInMeasure_of_norm_le_mul_add (D := 2) (c := fun _ => 0) tendsto_const_nhds hY
      (Eventually.of_forall fun n ω => by rw [norm_mul, Real.norm_two, add_zero])
  refine tendstoInMeasure_of_norm_le_add hc hY2 hZ ?_
  filter_upwards [eventually_gt_atTop 0] with n hn ω
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := norm_centering_le_sum (R := windowRule ha) ha hm hB hn ω
  have h2 : ∑ i ∈ range n, ‖(windowRule ha).displacement (coordinate Bool) i (samplePrefix i ω)
      (ω i)‖ ≤ 2 * ∑ i ∈ range n, windowWeights.toFun i (samplePrefix i ω) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => norm_displacement_windowRule_le ha i ω (ω i)
  rw [integral_coordinate] at h1
  set D := massVec ((windowRule ha).opinion n (samplePrefix n ω)) -
    empiricalMean (coordinate Bool) n (samplePrefix n ω) with hD
  set W := ∑ i ∈ range n, windowWeights.toFun i (samplePrefix i ω) with hW
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => windowWeights.nonneg i _
  have h3 : ‖D‖ ≤ 2 * a / n + 2 * ((n : ℝ)⁻¹ * W) := by
    have h4 : (n : ℝ) * ‖D‖ ≤ 2 * a + 2 * W := by
      have h5 := mul_nonneg ha (norm_nonneg D)
      linarith
    have h6 : 2 * a / n + 2 * ((n : ℝ)⁻¹ * W) = (2 * a + 2 * W) / n := by
      field_simp
    rw [h6, le_div_iff₀ hn0, mul_comm]
    exact h4
  have h7 : (windowRule ha).stateVec n (samplePrefix n ω) - massVec fairCoin =
      D + (empiricalMean (coordinate Bool) n (samplePrefix n ω) - massVec fairCoin) := by
    rw [hD, HarmonicRule.stateVec]
    abel
  rw [norm_norm, h7, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ((n : ℝ)⁻¹ * W))]
  exact (norm_add_le _ _).trans (add_le_add h3 le_rfl)



theorem featureLoss_horizon_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : Bool → H} {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ) (ω : ℕ → Bool) :
    (windowRule ha).featureLoss Φ (horizon k) (samplePrefix (horizon k) ω) ≤
      B ^ 2 * (horizon k / (a + windowStart (k + 1) (windowIndex (k + 1) ω) + 1)) := by
  have hJ := windowIndex_le (Nat.le_add_left 1 k) ω
  refine featureLoss_le_of_displacement_zero ha .of_discrete hB (horizon_pos k)
    (horizon_lt_windowStart hJ).le _ fun j hj hjA y z => ?_
  refine displacement_windowRule_eq_zero ha Φ (fun h => ?_) z
  have h1 : windowIndex (k + 1) (joinedPath (samplePrefix (horizon k) ω) y) =
      windowIndex (k + 1) ω := dependsOn_windowIndex (k + 1) fun m hm => by
    have h2 : m < horizon k := (mem_range.1 (mem_coe.1 hm)).trans_le (succ_le_horizon k)
    simp [joinedPath, samplePrefix, h2]
  have h3 := (refreshes_iff hj (hjA.trans_le ((windowStart_le_windowStop _ _).trans
    (windowStop_le_horizon _ _))) _).1 h
  rw [h1] at h3
  omega

 
theorem featureLoss_horizon_le_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : Bool → H} {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ) (ω : ℕ → Bool) :
    (windowRule ha).featureLoss Φ (horizon k) (samplePrefix (horizon k) ω) ≤
      B ^ 2 * (1 / 2) ^ (k + 1) := by
  refine (featureLoss_horizon_le ha hB k ω).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B))
  have h1 : (horizon k : ℝ) * 2 ^ (k + 1) ≤ windowStart (k + 1) (windowIndex (k + 1) ω) := by
    exact_mod_cast horizon_mul_le_windowStart (windowIndex_le (Nat.le_add_left 1 k) ω)
  have h2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  rw [div_le_iff₀ (by positivity), one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ h2]
  linarith

theorem tendsto_featureLoss_horizon {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : Bool → H} {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) (ω : ℕ → Bool) :
    Tendsto (fun k => (windowRule ha).featureLoss Φ (horizon k) (samplePrefix (horizon k) ω)) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => B ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (B ^ 2)
    rwa [mul_zero] at h
  exact squeeze_zero (fun k => featureLoss_nonneg ha .of_discrete hB _ _)
    (fun k => featureLoss_horizon_le_pow ha hB k ω) h1

 
theorem abs_windowForecast_sub_le (n : ℕ) (ω : ℕ → Bool) : |windowForecast ha n ω - 1 / 2| ≤
    ‖(windowRule ha).stateVec n (samplePrefix n ω) - massVec fairCoin‖ := by
  have h := PiLp.norm_apply_le ((windowRule ha).stateVec n (samplePrefix n ω) - massVec fairCoin)
    true
  rwa [PiLp.sub_apply, massVec_apply, fairCoin_real, ← windowForecast_eq_stateVec ha,
    Real.norm_eq_abs] at h

 
theorem not_boundedInProbability_stateVec : ¬ BoundedInProbability fairCoin
    fun n x => √n * ‖(windowRule ha).stateVec n x - massVec fairCoin‖ := by
  intro h
  obtain ⟨M, hM⟩ := h (1 / 2) one_half_pos
  have h1 := horizon_strictMono.tendsto_atTop.eventually hM
  have h2 := (tendsto_measureReal_windowForecast_near ha M).eventually_lt_const one_half_pos
  obtain ⟨k, h3, h4⟩ := (h1.and h2).exists
  have h5 : (Set.univ : Set (ℕ → Bool)) ⊆
      {ω | M < |√(horizon k) * ‖(windowRule ha).stateVec (horizon k) (samplePrefix (horizon k) ω) -
        massVec fairCoin‖|} ∪
          {ω | √(horizon k) * |windowForecast ha (horizon k) ω - 1 / 2| ≤ M} := by
    intro ω _
    by_cases hω : √(horizon k) * |windowForecast ha (horizon k) ω - 1 / 2| ≤ M
    · exact Or.inr hω
    · refine Or.inl ((not_le.1 hω).trans_le (le_trans ?_ (le_abs_self _)))
      exact mul_le_mul_of_nonneg_left (abs_windowForecast_sub_le ha _ ω) (Real.sqrt_nonneg _)
  have h6 := (measureReal_mono (μ := coinLaw) h5 (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at h6
  linarith [show coinLaw.real {ω | M < |√(horizon k) * ‖(windowRule ha).stateVec (horizon k)
    (samplePrefix (horizon k) ω) - massVec fairCoin‖|} ≤ 1 / 2 from h3]

 
theorem not_boundedInProbability_tracking : ¬ BoundedInProbability fairCoin
    fun n x => √n * ‖(windowRule ha).stateVec n x - empiricalVec n x‖ := fun h =>
  not_boundedInProbability_stateVec ha
    (h.of_le_add (boundedInProbability_empiricalVec (P := fairCoin)) (c := 0)
      (Eventually.of_forall fun n x => by
        have h1 := norm_sub_le_norm_sub_add_norm_sub ((windowRule ha).stateVec n x)
          (empiricalVec n x) (massVec fairCoin)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
        rw [mul_add] at h2
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), add_zero]
        exact h2))

end Conclusions

section Coverage

variable {a : ℝ} (ha : 0 < a)

 
theorem tendsto_credibleBall_windowRule {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k => coinLaw.real {ω | massVec fairCoin ∈ (windowRule ha.le).credibleBall
      (coordinate Bool) α (horizon k) (samplePrefix (horizon k) ω)}) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_)
    (tendsto_measureReal_windowForecast_near ha.le (1 / √α))
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  have h1 := (windowRule ha.le).sqrt_mul_credibleRadius_le ha (Φ := coordinate Bool) .of_discrete
    one_pos (fun y => (norm_coordinate y).le) hα (horizon k) (samplePrefix (horizon k) ω)
  rw [Set.mem_ofPred_eq, HarmonicRule.credibleBall, Set.mem_ofPred_eq, integral_coordinate] at hω
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) h1
  refine (abs_windowForecast_sub_le ha.le _ ω).trans ?_
  rw [norm_sub_rev]
  exact hω

 
theorem tendsto_equalTailed_windowRule {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k => coinLaw.real {ω | fairCoin.real {true} ∈ equalTailed
      ((windowRule ha.le).terminalLaw coinValue (horizon k) (samplePrefix (horizon k) ω)) α})
        atTop (𝓝 0) := by
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_)
    (tendsto_measureReal_windowForecast_near ha.le (1 / √(α / 2)))
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  have h1 := (windowRule ha.le).sqrt_mul_abs_sub_le_of_mem_equalTailed ha
    (measurable_of_countable coinValue) one_pos abs_coinValue_le hα (horizon k)
    (samplePrefix (horizon k) ω) hω
  rw [fairCoin_real, abs_sub_comm] at h1
  exact h1








theorem binary_tightness_necessity :
    (∀ i, DependsOn (Refreshes i) (range i : Set ℕ)) ∧
    (∀ (x : Fin 0 → Bool), (windowRule ha.le).opinion 0 x = fairCoin) ∧
    (∀ (i : ℕ) (ω : ℕ → Bool) (y : Bool),
      (Refreshes i ω → (windowRule ha.le).smoothing i (samplePrefix i ω, y) =
        (windowRule ha.le).opinion i (samplePrefix i ω)) ∧
      (¬ Refreshes i ω → (windowRule ha.le).smoothing i (samplePrefix i ω, y) =
        Measure.dirac y)) ∧
    Tendsto (fun i => coinLaw.real
      {ω | (windowRule ha.le).kernelMatrix i (samplePrefix i ω) ≠ 1}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n,
      diagonalGap (windowRule ha.le) i (samplePrefix i ω) ∂coinLaw) atTop (𝓝 0) ∧
    ConvergesInProbability fairCoin
      (fun n x => ‖(windowRule ha.le).stateVec n x - massVec fairCoin‖) 0 ∧
    (∀ ω, Tendsto (fun k => (windowRule ha.le).featureLoss (coordinate Bool) (horizon k)
      (samplePrefix (horizon k) ω)) atTop (𝓝 0)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun k => coinLaw.real {ω | massVec fairCoin ∈ (windowRule ha.le).credibleBall
        (coordinate Bool) α (horizon k) (samplePrefix (horizon k) ω)}) atTop (𝓝 0) ∧
      Tendsto (fun k => coinLaw.real {ω | fairCoin.real {true} ∈ equalTailed
        ((windowRule ha.le).terminalLaw coinValue (horizon k) (samplePrefix (horizon k) ω)) α})
        atTop (𝓝 0) :=
  ⟨dependsOn_refreshes, fun _ => rfl, fun _ _ y =>
    ⟨fun h => windowRule_smoothing_of_refreshes ha.le h y,
      fun h => windowRule_smoothing_of_not_refreshes ha.le h y⟩,
    tendsto_measureReal_kernelMatrix_ne_one ha.le, tendsto_mean_diagonalGap ha.le,
    converges_stateVec_windowRule ha.le,
    tendsto_featureLoss_horizon ha.le fun y => (norm_coordinate y).le,
    fun _ hα => ⟨tendsto_credibleBall_windowRule ha hα.1, tendsto_equalTailed_windowRule ha hα⟩⟩

end Coverage

end CovarianceLoss.Interior
