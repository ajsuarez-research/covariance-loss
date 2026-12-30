import CovarianceLoss.GaussianInterval.EventRefresh
import CovarianceLoss.GaussianInterval.PooledMidpoint
import CovarianceLoss.Intervention.FairCoin



























namespace CovarianceLoss.GaussianInterval.BinaryPrefix

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

 
structure IsBinaryPrefix (R : HarmonicRule Bool 1) : Prop where
  start : ∀ x, R.opinion 0 x = fairCoin
  refresh : ∀ x y, R.smoothing 0 (x, y) = R.opinion 0 x
  identity : ∀ x y, R.smoothing 1 (x, y) = Measure.dirac y

variable {R : HarmonicRule Bool 1}

 
theorem IsBinaryPrefix.opinion_one (h : IsBinaryPrefix R) (x : Fin 1 → Bool) :
    R.opinion 1 x = fairCoin := by
  have h1 := R.update 0 (Fin.init x) (x (Fin.last 0))
  rw [Fin.snoc_init_self, h.refresh, h.start,
    ofReal_smul_add_ofReal_smul (by norm_num) (by norm_num)] at h1
  exact h1

 
theorem IsBinaryPrefix.opinion_two (h : IsBinaryPrefix R) (x : Fin 1 → Bool) (b : Bool) :
    R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x b) =
      ENNReal.ofReal (2 / 3) • fairCoin + ENNReal.ofReal (1 / 3) • Measure.dirac b := by
  rw [R.update, h.identity, h.opinion_one]
  norm_num

 
theorem IsBinaryPrefix.historyLaw_eq (h : IsBinaryPrefix R) (x : Fin 1 → Bool) :
    historyLaw R 1 1 x = fairCoin.map fun b => Fin.snoc (α := fun _ => Bool) x b := by
  have h1 : (joinedHistory x 1 : (ℕ → Bool) → Fin (1 + 1) → Bool) =
      (fun b => Fin.snoc (α := fun _ => Bool) x b) ∘ fun y => y 0 :=
    funext fun y => Fin.append_right_eq_snoc x _
  have h2 : Measurable fun y : ℕ → Bool => y 0 := measurable_pi_apply 0
  have h3 : Measurable fun b : Bool => (Fin.snoc (α := fun _ => Bool) x b : Fin (1 + 1) → Bool) :=
    measurable_of_countable _
  rw [historyLaw, h1, ← Measure.map_map h3 h2, map_continuation_zero, h.opinion_one]

theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  cases b <;> simp [fairCoin]

theorem IsBinaryPrefix.historyLaw_singleton (h : IsBinaryPrefix R) (x : Fin 1 → Bool) (b : Bool) :
    historyLaw R 1 1 x {Fin.snoc (α := fun _ => Bool) x b} = 2⁻¹ := by
  have h1 : (fun c : Bool => Fin.snoc (α := fun _ => Bool) x c) ⁻¹'
      {Fin.snoc (α := fun _ => Bool) x b} = {b} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hc => (Fin.snoc_inj.1 hc).2, fun hc => by rw [hc]⟩
  rw [h.historyLaw_eq, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    h1, fairCoin_singleton]

 
theorem IsBinaryPrefix.integral_opinion (h : IsBinaryPrefix R) (x : Fin 1 → Bool) (b : Bool)
    (g : Bool → ℝ) : ∫ y, g y ∂(R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x b)) =
      2 / 3 * ∫ y, g y ∂fairCoin + 1 / 3 * g b := by
  have h1 : ENNReal.ofReal (2 / 3) ≠ ∞ := ENNReal.ofReal_ne_top
  have h2 : ENNReal.ofReal (1 / 3) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [h.opinion_two, integral_add_measure (Integrable.of_finite.smul_measure h1)
    (Integrable.of_finite.smul_measure h2), integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]

 
theorem IsBinaryPrefix.integral_opinion_two (h : IsBinaryPrefix R) (x : Fin 1 → Bool) :
    ∫ y, coinValue y ∂(R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x false)) = 1 / 3 ∧
      ∫ y, coinValue y ∂(R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x true)) = 2 / 3 := by
  rw [h.integral_opinion, h.integral_opinion, integral_coinValue]
  norm_num [coinValue]

theorem coinValue_sq (b : Bool) : coinValue b ^ 2 = coinValue b := by
  cases b <;> simp [coinValue]

 
theorem IsBinaryPrefix.featureVariance_opinion_two (h : IsBinaryPrefix R) (z : Fin (1 + 1) → Bool) :
    featureVariance (R.opinion (1 + 1) z) coinValue = 2 / 9 := by
  have h1 : z = Fin.snoc (α := fun _ => Bool) (Fin.init z) (z (Fin.last 1)) :=
    (Fin.snoc_init_self z).symm
  rw [h1, featureVariance]
  simp only [Real.norm_eq_abs, sq_abs, coinValue_sq]
  rw [h.integral_opinion, integral_coinValue]
  cases z (Fin.last 1) <;> norm_num [coinValue]

theorem IsBinaryPrefix.real_opinion_two (h : IsBinaryPrefix R) (x : Fin 1 → Bool) (b c : Bool) :
    (R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x b)).real {c} =
      if c = b then 2 / 3 else 1 / 3 := by
  have h1 : ENNReal.ofReal (2 / 3) * 2⁻¹ ≠ ∞ := by finiteness
  have h2 : ENNReal.ofReal (1 / 3) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [h.opinion_two, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fairCoin_singleton, Measure.dirac_apply' _ (measurableSet_singleton c)]
  by_cases hc : c = b
  · subst hc
    simp only [Set.indicator_of_mem (Set.mem_singleton c), Pi.one_apply, mul_one, ite_true]
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  · have h3 : b ∉ ({c} : Set Bool) := fun hb => hc (Set.mem_singleton_iff.1 hb).symm
    rw [Set.indicator_of_notMem h3, mul_zero, add_zero, ite_eq_right hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num

 
theorem integral_coinValue_eq (q : Measure Bool) [IsProbabilityMeasure q] :
    ∫ y, coinValue y ∂q = q.real {true} := by
  have h1 : coinValue = ({true} : Set Bool).indicator fun _ => (1 : ℝ) := by
    funext b
    cases b <;> simp [coinValue]
  rw [h1, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one]



theorem IsBinaryPrefix.map_stickLaw_opinion_two (h : IsBinaryPrefix R) (x : Fin 1 → Bool) :
    (stickLaw ((1 : ℝ) + (1 + 1 : ℕ)) (by positivity)
        (R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x false))).map
          (fun p : ProbabilityMeasure Bool => ∫ y, coinValue y ∂(p : Measure Bool)) =
        betaMeasure 1 2 ∧
      (stickLaw ((1 : ℝ) + (1 + 1 : ℕ)) (by positivity)
        (R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x true))).map
          (fun p : ProbabilityMeasure Bool => ∫ y, coinValue y ∂(p : Measure Bool)) =
        betaMeasure 2 1 := by
  have h1 (b : Bool) := stickLaw_beta (s := (1 : ℝ) + (1 + 1 : ℕ)) (by positivity)
    (R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x b)) {true} (measurableSet_singleton _)
  have h2 : (fun p : ProbabilityMeasure Bool => ∫ y, coinValue y ∂(p : Measure Bool)) =
      fun p : ProbabilityMeasure Bool => (evaluation Bool p).real {true} :=
    funext fun p => integral_coinValue_eq _
  rw [h2, h1, h1, h.real_opinion_two, h.real_opinion_two]
  norm_num

 
theorem IsBinaryPrefix.integral_sub_mean_sq (h : IsBinaryPrefix R) (z : Fin (1 + 1) → Bool) :
    ∫ p : ProbabilityMeasure Bool, (∫ y, coinValue y ∂(p : Measure Bool) -
        ∫ y, coinValue y ∂(R.opinion (1 + 1) z)) ^ 2
          ∂(stickLaw ((1 : ℝ) + (1 + 1 : ℕ)) (by positivity) (R.opinion (1 + 1) z)) = 1 / 18 := by
  have hf : StronglyMeasurable coinValue := .of_discrete
  have h1 := variance_of_beta (s := (1 : ℝ) + (1 + 1 : ℕ)) (by positivity)
    (stickLaw_beta (by positivity) (R.opinion (1 + 1) z)) hf MemLp.of_discrete
  rw [h.featureVariance_opinion_two] at h1
  simp only [Real.norm_eq_abs, sq_abs, evaluation_apply] at h1
  rw [h1]
  norm_num

 
theorem IsBinaryPrefix.closure_convexHull_eq (h : IsBinaryPrefix R) (x : Fin 1 → Bool) (b : Bool) :
    closure (convexHull ℝ ((R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x b)).map
      coinValue).support) = Set.Icc 0 1 := by
  have hq (c : Bool) : R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x b) {c} ≠ 0 := by
    intro h0
    have h1 := h.real_opinion_two x b c
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
    split_ifs at h1 <;> norm_num at h1
  have hm : Measurable coinValue := measurable_of_countable _
  refine Set.Subset.antisymm (closure_minimal (convexHull_min ?_ (convex_Icc 0 1)) isClosed_Icc) ?_
  · refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    refine (ae_map_iff hm.aemeasurable measurableSet_Icc).2 (ae_of_all _ fun c => ?_)
    cases c <;> simp [coinValue]
  · have h0 := mem_support_map_of_singleton (f := coinValue) (hq false)
    have h1 := mem_support_map_of_singleton (f := coinValue) (hq true)
    rw [show coinValue false = 0 by simp [coinValue]] at h0
    rw [show coinValue true = 1 by simp [coinValue]] at h1
    rw [← segment_eq_Icc zero_le_one]
    exact (segment_subset_convexHull h0 h1).trans subset_closure



theorem IsBinaryPrefix.support_midpointLaw_eq (h : IsBinaryPrefix R) (x : Fin 1 → Bool) :
    (midpointKernel R one_pos (1 + 1) coinValue
        (Fin.snoc (α := fun _ => Bool) x false)).support = Set.Icc (1 / 6) (2 / 3) ∧
      (midpointKernel R one_pos (1 + 1) coinValue
        (Fin.snoc (α := fun _ => Bool) x true)).support = Set.Icc (1 / 3) (5 / 6) := by
  have hf : StronglyMeasurable coinValue := .of_discrete
  have hb : ∀ y, ‖coinValue y‖ ≤ 1 := abs_coinValue_le
  have key (b : Bool) : (midpointKernel R one_pos (1 + 1) coinValue
      (Fin.snoc (α := fun _ => Bool) x b)).support =
        (fun u => (1 / 2 : ℝ) • (∫ y, coinValue y ∂(R.opinion (1 + 1)
          (Fin.snoc (α := fun _ => Bool) x b)) + u)) '' Set.Icc 0 1 := by
    rw [midpointKernel_apply R one_pos _ hf, support_midpointLaw _ _ hf hb,
      h.closure_convexHull_eq]
  obtain ⟨hm₀, hm₁⟩ := h.integral_opinion_two x
  constructor
  · rw [key, hm₀]
    ext w
    simp only [Set.mem_image, Set.mem_Icc, smul_eq_mul]
    exact ⟨fun ⟨u, hu, hw⟩ => ⟨by linarith, by linarith⟩, fun hw =>
      ⟨2 * w - 1 / 3, ⟨by linarith, by linarith⟩, by ring⟩⟩
  · rw [key, hm₁]
    ext w
    simp only [Set.mem_image, Set.mem_Icc, smul_eq_mul]
    exact ⟨fun ⟨u, hu, hw⟩ => ⟨by linarith, by linarith⟩, fun hw =>
      ⟨2 * w - 2 / 3, ⟨by linarith, by linarith⟩, by ring⟩⟩

variable (hR : IsBinaryPrefix R)

include hR in
 
theorem IsBinaryPrefix.lintegral_branchCoupling_eq (z : Fin (1 + 1) → Bool) :
    ∫⁻ w, edist w.1 w.2 ^ 2 ∂(R.branchCoupling one_pos coinValue (1 + 1) z) =
      ENNReal.ofReal (1 / 72) := by
  rw [R.lintegral_branchCoupling one_pos (1 + 1) z .of_discrete
    MemLp.of_discrete, hR.featureVariance_opinion_two]
  norm_num

include hR in
 
theorem IsBinaryPrefix.value_eq (x : Fin 1 → Bool) :
    (∫ z, featureVariance (R.opinion (1 + 1) z) coinValue ∂(historyLaw R 1 1 x)) /
      (4 * ((1 : ℝ) + (1 + 1 : ℕ) + 1)) = 1 / 72 := by
  simp only [hR.featureVariance_opinion_two]
  rw [integral_const, probReal_univ, one_smul]
  norm_num

include hR in
 
theorem IsBinaryPrefix.pooledCoupling_eq (x : Fin 1 → Bool) :
    R.pooledCoupling one_pos coinValue 1 1 x =
        (2⁻¹ : ℝ≥0∞) • R.branchCoupling one_pos coinValue (1 + 1)
          (Fin.snoc (α := fun _ => Bool) x false) +
        (2⁻¹ : ℝ≥0∞) • R.branchCoupling one_pos coinValue (1 + 1)
          (Fin.snoc (α := fun _ => Bool) x true) ∧
      ∫⁻ w, edist w.1 w.2 ^ 2 ∂(R.pooledCoupling one_pos coinValue 1 1 x) =
        ENNReal.ofReal (1 / 72) := by
  constructor
  · ext s hs
    rw [pooledCoupling, Measure.bind_apply hs (Kernel.aemeasurable _), hR.historyLaw_eq,
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_of_countable _), fairCoin,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac]
    rfl
  · rw [R.lintegral_pooledCoupling, hR.value_eq]

include hR in
 
theorem IsBinaryPrefix.conditional_minimax_eq (x : Fin 1 → Bool) :
    ⨆ R' ∈ continuationRules R (1 + 1),
        expectedCost R' coinValue 1 1 x (midpointKernel R one_pos (1 + 1) coinValue) =
      ENNReal.ofReal (1 / 72) ∧
    ⨅ (κ : Kernel (Fin (1 + 1) → Bool) ℝ) (_ : IsMarkovKernel κ),
        ⨆ R' ∈ continuationRules R (1 + 1), expectedCost R' coinValue 1 1 x κ =
      ENNReal.ofReal (1 / 72) := by
  have hf : StronglyMeasurable coinValue := .of_discrete
  have h1 := iSup_expectedCost_midpointKernel R (k := 1) x one_pos (by norm_num) hf
    MemLp.of_discrete
  rw [hR.value_eq] at h1
  have h2 := isMarkovKernel_midpointKernel R one_pos (1 + 1) hf
  exact ⟨h1.1, le_antisymm ((iInf₂_le _ h2).trans h1.1.le)
    (le_iInf fun κ => le_iInf fun _ => h1.2 κ)⟩

include hR in
 
theorem IsBinaryPrefix.iSup_pooled_lt (x : Fin 1 → Bool) :
    ⨆ R' ∈ continuationRules R (1 + 1),
        quadraticTransportSq
          (midpointKernel R one_pos (1 + 1) coinValue ∘ₘ historyLaw R 1 1 x)
          ((continuation (R'.future 1) x).map (R'.terminalFeature coinValue 1 x)) <
      ENNReal.ofReal (1 / 72) := by
  have hp (b : Bool) : historyLaw R 1 1 x {Fin.snoc (α := fun _ => Bool) x b} ≠ 0 := by
    rw [hR.historyLaw_singleton]
    simp
  have hq (b c : Bool) :
      R.opinion (1 + 1) (Fin.snoc (α := fun _ => Bool) x b) {c} ≠ 0 := by
    intro h0
    have h1 := hR.real_opinion_two x b c
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
    split_ifs at h1 <;> norm_num at h1
  obtain ⟨hm₀, hm₁⟩ := hR.integral_opinion_two x
  have h1 := R.iSup_pooled_transport_lt one_pos (f := coinValue) (n := 1) (k := 1) x le_rfl
    (hp false) (hp true) (hq false true) (hq true false) (by rw [hm₀, hm₁]; norm_num)
    (by rw [hm₀, hm₁]; norm_num [coinValue])
  rwa [hR.value_eq] at h1

include hR in
 
theorem IsBinaryPrefix.pooled_lt (x : Fin 1 → Bool) {R' : HarmonicRule Bool 1}
    (hR' : R' ∈ continuationRules R (1 + 1)) :
    quadraticTransportSq (midpointKernel R one_pos (1 + 1) coinValue ∘ₘ historyLaw R 1 1 x)
        ((continuation (R'.future 1) x).map (R'.terminalFeature coinValue 1 x)) <
      ENNReal.ofReal (1 / 72) :=
  (le_iSup₂ (f := fun (T : HarmonicRule Bool 1) (_ : T ∈ continuationRules R (1 + 1)) =>
    quadraticTransportSq (midpointKernel R one_pos (1 + 1) coinValue ∘ₘ historyLaw R 1 1 x)
      ((continuation (T.future 1) x).map (T.terminalFeature coinValue 1 x))) R' hR').trans_lt
        (hR.iSup_pooled_lt x)

include hR in
 
theorem IsBinaryPrefix.pooled_minimax_lt (x : Fin 1 → Bool) :
    ⨅ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (1 + 1),
        quadraticTransportSq ν
          ((continuation (R'.future 1) x).map (R'.terminalFeature coinValue 1 x)) <
      ENNReal.ofReal (1 / 72) := by
  have hf : StronglyMeasurable coinValue := .of_discrete
  have h1 := isMarkovKernel_midpointKernel R one_pos (1 + 1) hf
  have h2 : IsProbabilityMeasure
      (midpointKernel R one_pos (1 + 1) coinValue ∘ₘ historyLaw R 1 1 x) := inferInstance
  exact (iInf₂_le _ h2).trans_lt (hR.iSup_pooled_lt x)

 
theorem exists_isBinaryPrefix : ∃ R : HarmonicRule Bool 1, IsBinaryPrefix R := by
  let S : ∀ n, Set (Fin n → Bool) := fun n => {_x | n = 0}
  have hS (n : ℕ) : MeasurableSet (S n) := MeasurableSet.const (n = 0)
  refine ⟨refreshOn fairCoin zero_le_one hS, fun x => rfl, fun x y => ?_, fun x y => ?_⟩
  · exact refreshOn_smoothing_of_mem fairCoin zero_le_one hS (show x ∈ S 0 from rfl) y
  · exact refreshOn_smoothing_of_notMem fairCoin zero_le_one hS
      (show x ∉ S 1 from fun h => one_ne_zero h) y

end CovarianceLoss.GaussianInterval.BinaryPrefix
