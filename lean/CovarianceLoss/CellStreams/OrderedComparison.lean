import CovarianceLoss.CellStreams.GaussianSpectrum
import CovarianceLoss.PersistentCoverage.EigenvalueOrder
import CovarianceLoss.PersistentCoverage.WithinCellCoverage
























namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
  CovarianceLoss.Intervention CovarianceLoss.PersistentCoverage CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Event

variable {g lam : ℕ → ℝ}

 
theorem chiSum_mono (h : ∀ j, g j ≤ lam j) (z : ℕ → ℝ) : chiSum g z ≤ chiSum lam z :=
  tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h j) (sq_nonneg _))

 
noncomputable def restSum (lam : ℕ → ℝ) (j₀ : ℕ) (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' j, if j = j₀ then 0 else ENNReal.ofReal (lam j * z j ^ 2)

theorem chiSum_eq_add_restSum (lam : ℕ → ℝ) (j₀ : ℕ) (z : ℕ → ℝ) :
    chiSum lam z = ENNReal.ofReal (lam j₀ * z j₀ ^ 2) + restSum lam j₀ z := by
  rw [chiSum, tsum_eq_add_tsum_ite j₀, restSum]
  congr 1
  exact tsum_congr fun j => by split_ifs <;> rfl

theorem restSum_mono (h : ∀ j, g j ≤ lam j) (j₀ : ℕ) (z : ℕ → ℝ) :
    restSum g j₀ z ≤ restSum lam j₀ z := by
  refine tsum_le_tsum fun j => ?_
  beta_reduce
  split_ifs with h1
  · exact le_rfl
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h j) (sq_nonneg _))

 
theorem chiSum_lt_of_event (hg : ∀ j, 0 ≤ g j) (h : ∀ j, g j ≤ lam j) {j₀ : ℕ} (hj : g j₀ < lam j₀)
    {c : ℝ} (hc : 0 < c) {z : ℕ → ℝ}
    (h1 : restSum lam j₀ z < ENNReal.ofReal (eventGap (lam j₀) (g j₀) c))
    (h2 : c / lam j₀ < z j₀ ^ 2) (h3 : g j₀ * z j₀ ^ 2 < c - eventGap (lam j₀) (g j₀) c) :
    chiSum g z < ENNReal.ofReal c ∧ ENNReal.ofReal c < chiSum lam z := by
  have ha : 0 < lam j₀ := (hg j₀).trans_lt hj
  have hε : 0 < eventGap (lam j₀) (g j₀) c := by
    have := sub_pos.2 hj
    unfold eventGap
    positivity
  have h0 : 0 ≤ g j₀ * z j₀ ^ 2 := mul_nonneg (hg j₀) (sq_nonneg _)
  constructor
  · have h4 : ENNReal.ofReal c = ENNReal.ofReal (c - eventGap (lam j₀) (g j₀) c) +
        ENNReal.ofReal (eventGap (lam j₀) (g j₀) c) := by
      rw [← ENNReal.ofReal_add (h0.trans h3.le) hε.le, sub_add_cancel]
    rw [chiSum_eq_add_restSum g j₀, h4]
    exact ENNReal.add_lt_add ((ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt h3)).2 h3)
      ((restSum_mono h j₀ z).trans_lt h1)
  · rw [div_lt_iff₀ ha] at h2
    rw [chiSum_eq_add_restSum lam j₀]
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hc.trans (by linarith))).2 ?_) le_self_add
    linarith

 
noncomputable def tailSum (lam : ℕ → ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (lam (j + n) * z (j + n) ^ 2)



theorem measure_tail_pos (h0 : ∀ j, 0 ≤ lam j) (hs : Summable lam) {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : ∑' j, lam (j + n) < ε / 4) :
    0 < normalLaw {z | tailSum lam n z < ENNReal.ofReal (ε / 2)} := by
  have hm : Measurable (tailSum lam n) :=
    Measurable.tsum fun j =>
      (((measurable_pi_apply (j + n)).pow_const 2).const_mul _).ennreal_ofReal
  have h1 (j : ℕ) : ∫⁻ z, ENNReal.ofReal (lam j * z j ^ 2) ∂normalLaw = ENNReal.ofReal (lam j) := by
    have h2 : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂gaussianReal 0 1 = 1 := by
      have h3 : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
      have h4 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
        have h5 := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_sub h3] at h5
        simpa using h5
      rw [← ofReal_integral_eq_lintegral_ofReal h3.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
        h4, ENNReal.ofReal_one]
    simp only [ENNReal.ofReal_mul (h0 j)]
    rw [lintegral_const_mul _ (((measurable_pi_apply j).pow_const 2).ennreal_ofReal)]
    have h6 := (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) j)
    have h7 := h6.lintegral_comp (f := fun t : ℝ => ENNReal.ofReal (t ^ 2)) (by fun_prop)
    rw [h2] at h7
    rw [normalLaw]
    exact (congrArg _ h7).trans (mul_one _)
  have h2 : ∫⁻ z, tailSum lam n z ∂normalLaw = ENNReal.ofReal (∑' j, lam (j + n)) := by
    simp only [tailSum]
    rw [lintegral_tsum fun j => ((((measurable_pi_apply (j + n)).pow_const 2).const_mul
      _).ennreal_ofReal).aemeasurable, ENNReal.ofReal_tsum_of_nonneg (fun j => h0 _)
        ((summable_nat_add_iff n).2 hs)]
    exact tsum_congr fun j => h1 (j + n)
  have h3 := mul_meas_ge_le_lintegral (μ := normalLaw) hm (ENNReal.ofReal (ε / 2))
  rw [h2] at h3
  have hB : MeasurableSet {z | tailSum lam n z < ENNReal.ofReal (ε / 2)} :=
    measurableSet_lt hm measurable_const
  rw [pos_iff_ne_zero]
  intro h4
  have h5 : normalLaw {z | ENNReal.ofReal (ε / 2) ≤ tailSum lam n z} = 1 := by
    have h6 : {z | ENNReal.ofReal (ε / 2) ≤ tailSum lam n z} =
        {z | tailSum lam n z < ENNReal.ofReal (ε / 2)}ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [h6, prob_compl_eq_one_iff hB, h4]
  rw [h5, mul_one, ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun j => h0 _)] at h3
  linarith

 
def finitePart (lam : ℕ → ℝ) (j₀ n : ℕ) (ε : ℝ) (I : Set ℝ) : Set (ℕ → ℝ) :=
  Set.pi (Finset.range n) fun j => if j = j₀ then I else {t | lam j * t ^ 2 < ε / (2 * n)}



theorem measure_finitePart_pos {j₀ n : ℕ} (hj : j₀ < n) {ε : ℝ} (hε : 0 < ε) {I : Set ℝ}
    (hI : IsOpen I) (hne : I.Nonempty) : 0 < normalLaw (finitePart lam j₀ n ε I) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j₀).trans_lt hj
  have hDo (j : ℕ) : IsOpen (if j = j₀ then I else {t : ℝ | lam j * t ^ 2 < ε / (2 * n)}) := by
    split_ifs
    · exact hI
    · exact isOpen_lt (by fun_prop) continuous_const
  have hDn (j : ℕ) : (if j = j₀ then I else {t : ℝ | lam j * t ^ 2 < ε / (2 * n)}).Nonempty := by
    split_ifs
    · exact hne
    · refine ⟨0, ?_⟩
      rw [Set.mem_ofPred_eq, zero_pow two_ne_zero, mul_zero]
      positivity
  rw [normalLaw, finitePart, Measure.infinitePi_pi _ fun j _ => (hDo j).measurableSet]
  have _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (hDo j).measure_ne_zero _ (hDn j))

theorem measurable_tailSum {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℕ → ℝ} {n : ℕ}
    (hZ : ∀ j, Measurable fun ω => Z ω (j + n)) : Measurable fun ω => tailSum lam n (Z ω) :=
  Measurable.tsum fun j => (((hZ j).pow_const 2).const_mul _).ennreal_ofReal

 
abbrev coordinates (S : Set ℕ) : MeasurableSpace (ℕ → ℝ) :=
  ⨆ j ∈ S, (inferInstance : MeasurableSpace ℝ).comap fun z : ℕ → ℝ => z j

theorem measurable_coordinates {S : Set ℕ} {j : ℕ} (hj : j ∈ S) :
    Measurable[coordinates S] fun z : ℕ → ℝ => z j :=
  (comap_measurable (fun z : ℕ → ℝ => z j)).mono
    (le_iSup₂ (f := fun j (_ : j ∈ S) => (inferInstance : MeasurableSpace ℝ).comap
      fun z : ℕ → ℝ => z j) j hj) le_rfl

 
theorem indep_coordinates {S T : Set ℕ} (h : Disjoint S T) :
    Indep (coordinates S) (coordinates T) normalLaw :=
  indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le)
    (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ t => t)
      fun _ => measurable_id) h

 
theorem measure_finitePart_inter_tail (j₀ n : ℕ) (ε : ℝ) {I : Set ℝ} (hI : IsOpen I) :
    normalLaw (finitePart lam j₀ n ε I ∩ {z | tailSum lam n z < ENNReal.ofReal (ε / 2)}) =
      normalLaw (finitePart lam j₀ n ε I) *
        normalLaw {z | tailSum lam n z < ENNReal.ofReal (ε / 2)} := by
  have hind : Indep (coordinates {j | j < n}) (coordinates {j | n ≤ j}) normalLaw :=
    indep_coordinates (Set.disjoint_left.2 fun j (h1 : j < n) (h2 : n ≤ j) => not_lt.2 h2 h1)
  refine (Indep_iff _ _ _).1 hind _ _ ?_ ?_
  · have h1 : finitePart lam j₀ n ε I = ⋂ j ∈ Finset.range n, (fun z : ℕ → ℝ => z j) ⁻¹'
        (if j = j₀ then I else {t : ℝ | lam j * t ^ 2 < ε / (2 * n)}) := by
      ext z
      simp only [finitePart, Set.mem_pi, Set.mem_iInter, Set.mem_preimage, Finset.mem_coe]
    rw [h1]
    refine Finset.measurableSet_biInter _ fun j hj1 => ?_
    refine measurable_coordinates (S := {j | j < n}) (Finset.mem_range.1 hj1) ?_
    split_ifs
    · exact hI.measurableSet
    · exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  · exact @measurable_tailSum lam (ℕ → ℝ) (coordinates {j | n ≤ j}) (fun z => z) n
      (fun j => measurable_coordinates (S := {j | n ≤ j}) (Nat.le_add_left n j)) _ measurableSet_Iio

 
theorem restSum_lt {j₀ n : ℕ} (hj : j₀ < n) {ε : ℝ} (hε : 0 < ε) {I : Set ℝ} {z : ℕ → ℝ}
    (h1 : z ∈ finitePart lam j₀ n ε I) (h2 : tailSum lam n z < ENNReal.ofReal (ε / 2)) :
    restSum lam j₀ z < ENNReal.ofReal ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j₀).trans_lt hj
  have h3 : restSum lam j₀ z = ∑ j ∈ Finset.range n,
      (if j = j₀ then 0 else ENNReal.ofReal (lam j * z j ^ 2)) + tailSum lam n z := by
    rw [restSum, ← Summable.sum_add_tsum_nat_add' (k := n) CompleteLattice.summable]
    congr 1
    refine tsum_congr fun j => ?_
    rw [ite_eq_right (by omega)]
  have h4 : ∑ j ∈ Finset.range n, (if j = j₀ then 0 else ENNReal.ofReal (lam j * z j ^ 2)) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (ε / (2 * n))) fun j hj1 => ?_).trans
      (le_of_eq ?_)
    · have h5 := h1 j (Finset.mem_coe.2 hj1)
      beta_reduce at h5
      split_ifs at h5 ⊢ with h6
      · exact zero_le
      · exact ENNReal.ofReal_le_ofReal (le_of_lt h5)
    · rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le]
      congr 1
      field_simp
  rw [h3]
  calc _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4) h4 h2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]




theorem measure_event_pos (h0 : ∀ j, 0 ≤ lam j) (hs : Summable lam) (j₀ : ℕ) {ε : ℝ} (hε : 0 < ε)
    {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) :
    0 < normalLaw {z | restSum lam j₀ z < ENNReal.ofReal ε ∧ z j₀ ∈ I} := by
  obtain ⟨n, hn, hj⟩ : ∃ n, ∑' j, lam (j + n) < ε / 4 ∧ j₀ < n :=
    (((_root_.tendsto_sum_nat_add lam).eventually (gt_mem_nhds (by positivity))).and
      (eventually_gt_atTop j₀)).exists
  have h2 : 0 < normalLaw
      (finitePart lam j₀ n ε I ∩ {z | tailSum lam n z < ENNReal.ofReal (ε / 2)}) := by
    rw [measure_finitePart_inter_tail j₀ n ε hI]
    exact ENNReal.mul_pos (measure_finitePart_pos hj hε hI hne).ne'
      (measure_tail_pos h0 hs hε hn).ne'
  refine h2.trans_le (measure_mono fun z hz => ⟨restSum_lt hj hε hz.1 hz.2, ?_⟩)
  have h3 := hz.1 j₀ (Finset.mem_coe.2 (Finset.mem_range.2 hj))
  beta_reduce at h3
  rwa [ite_eq_left rfl] at h3



theorem measure_chiSum_lt (hg : ∀ j, 0 ≤ g j) (h : ∀ j, g j ≤ lam j) (hs : Summable lam) {j₀ : ℕ}
    (hj : g j₀ < lam j₀) {c : ℝ} (hc : 0 < c) :
    normalLaw.real {z | chiSum lam z ≤ ENNReal.ofReal c} <
      normalLaw.real {z | chiSum g z ≤ ENNReal.ofReal c} := by
  have ha : 0 < lam j₀ := (hg j₀).trans_lt hj
  have hε : 0 < eventGap (lam j₀) (g j₀) c := by
    have := sub_pos.2 hj
    unfold eventGap
    positivity
  have hIo : IsOpen {t : ℝ | c / lam j₀ < t ^ 2 ∧
      g j₀ * t ^ 2 < c - eventGap (lam j₀) (g j₀) c} :=
    (isOpen_lt continuous_const (continuous_pow 2)).inter
      (isOpen_lt (continuous_const.mul (continuous_pow 2)) continuous_const)
  have hIn : {t : ℝ | c / lam j₀ < t ^ 2 ∧
      g j₀ * t ^ 2 < c - eventGap (lam j₀) (g j₀) c}.Nonempty := by
    obtain ⟨z, -, h1, h2⟩ := printedEvent_nonempty (m := Unit) (v := fun _ => lam j₀) (j₀ := ())
      (c := c) (hg j₀) hj hc
    exact ⟨z (), h1, h2⟩
  have h1 := measure_event_pos (fun j => (hg j).trans (h j)) hs j₀ hε hIo hIn
  have hm : MeasurableSet {z | chiSum lam z ≤ ENNReal.ofReal c} :=
    measurableSet_le (measurable_chiSum lam) measurable_const
  have h2 : {z | restSum lam j₀ z < ENNReal.ofReal (eventGap (lam j₀) (g j₀) c) ∧
      z j₀ ∈ {t : ℝ | c / lam j₀ < t ^ 2 ∧ g j₀ * t ^ 2 < c - eventGap (lam j₀) (g j₀) c}} ⊆
      {z | chiSum g z ≤ ENNReal.ofReal c} \ {z | chiSum lam z ≤ ENNReal.ofReal c} := by
    rintro z ⟨h3, h4, h5⟩
    obtain ⟨h6, h7⟩ := chiSum_lt_of_event hg h hj hc h3 h4 h5
    exact ⟨h6.le, not_le.2 h7⟩
  have h3 : {z | chiSum lam z ≤ ENNReal.ofReal c} ⊆ {z | chiSum g z ≤ ENNReal.ofReal c} :=
    fun z hz => (chiSum_mono h z).trans hz
  have h4 := measureReal_sdiff (μ := normalLaw) h3 hm
  have h5 : 0 < normalLaw.real
      ({z | chiSum g z ≤ ENNReal.ofReal c} \ {z | chiSum lam z ≤ ENNReal.ofReal c}) :=
    ENNReal.toReal_pos (h1.trans_le (measure_mono h2)).ne' (measure_ne_top _ _)
  linarith

end Event

section Laws

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {N N' : Measure H}
  [IsGaussian N] [IsGaussian N']




theorem normCDF_le_of_minMax (h0 : ∫ x, x ∂N = 0) (h0' : ∫ x, x ∂N' = 0)
    (h : ∀ x, ⟪featureCovariance N id x, x⟫ ≤ ⟪featureCovariance N' id x, x⟫) {r : ℝ}
    (hr : 0 ≤ r) : normCDF N' r ≤ normCDF N r := by
  obtain ⟨u, g, hS, -, hg⟩ := exists_orderedSpectrum (IsGaussian.memLp_two_id (μ := N)) h0
  obtain ⟨v, lam, hT, -, hl⟩ := exists_orderedSpectrum (IsGaussian.memLp_two_id (μ := N')) h0'
  rw [normCDF_eq_chiSum h0 hS hg hr, normCDF_eq_chiSum h0' hT hl hr]
  exact measureReal_mono fun z hz => (chiSum_mono (hS.mono hT h) z).trans hz



theorem normCDF_lt_of_minMax (h0 : ∫ x, x ∂N = 0) (h0' : ∫ x, x ∂N' = 0)
    (h : ∀ x, ⟪featureCovariance N id x, x⟫ ≤ ⟪featureCovariance N' id x, x⟫)
    (ht : ∫ x, ‖x‖ ^ 2 ∂N < ∫ x, ‖x‖ ^ 2 ∂N') {r : ℝ} (hr : 0 < r) :
    normCDF N' r < normCDF N r := by
  obtain ⟨u, g, hS, hgs, hg⟩ := exists_orderedSpectrum (IsGaussian.memLp_two_id (μ := N)) h0
  obtain ⟨v, lam, hT, hls, hl⟩ := exists_orderedSpectrum (IsGaussian.memLp_two_id (μ := N')) h0'
  rw [normCDF_eq_chiSum h0 hS hg hr.le, normCDF_eq_chiSum h0' hT hl hr.le]
  obtain ⟨j₀, hj⟩ : ∃ j, g j < lam j := by
    by_contra h1
    push Not at h1
    exact absurd (hasSum_le h1 hls hgs) (not_le.2 ht)
  exact measure_chiSum_lt hS.nonneg (hS.mono hT h) hls.summable hj (by positivity)

end Laws

section WithinCell

variable {E : Type*} [MeasurableSpace E] {J : Type*} [Fintype J] {cell : E → J} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {P : Measure E} [IsProbabilityMeasure P]
  {Φ : E → H} {B c : ℝ}

 
noncomputable def withinTrace (cell : E → J) (P : Measure E) (Φ : E → H) : ℝ :=
  ∑ j, P.real (cell ⁻¹' {j}) * featureVariance P[|cell ⁻¹' {j}] Φ

theorem hasSum_withinCovariance {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H)
    (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    HasSum (fun i => ⟪withinCovariance cell P Φ (b i), b i⟫) (withinTrace cell P Φ) := by
  simp only [withinCovariance, sum_apply, smul_apply, sum_inner, real_inner_smul_left, withinTrace]
  refine hasSum_sum fun j _ => ?_
  have _ : IsProbabilityMeasure P[|cell ⁻¹' {j}] := cond_isProbabilityMeasure (hP j)
  exact (featureCovariance_trace b
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB))).mul_left _

theorem integral_norm_sq_eq_trace {N : Measure H} [IsProbabilityMeasure N] (hL : MemLp id 2 N)
    (h0 : ∫ x, x ∂N = 0) {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H) :
    HasSum (fun i => ⟪featureCovariance N id (b i), b i⟫) (∫ x, ‖x‖ ^ 2 ∂N) := by
  have h1 := featureCovariance_trace b hL
  rw [featureVariance] at h1
  simpa only [id_eq, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] using h1

variable {N N' : Measure H} [IsGaussian N] [IsGaussian N']

 
theorem trace_gap (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hc : 1 / 2 < c) (h0 : ∫ x, x ∂N = 0) (h0' : ∫ x, x ∂N' = 0)
    (hN : featureCovariance N id =
      betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ)
    (hN' : featureCovariance N' id =
      betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ) :
    ∫ x, ‖x‖ ^ 2 ∂N' - ∫ x, ‖x‖ ^ 2 ∂N =
      2 * c ^ 2 * (1 - c) / (2 * c - 1) * withinTrace cell P Φ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable w := countable_orthonormal b.orthonormal
  have h1 := (integral_norm_sq_eq_trace IsGaussian.memLp_two_id h0' b).sub
    (integral_norm_sq_eq_trace IsGaussian.memLp_two_id h0 b)
  have h2 := (hasSum_withinCovariance b hP hΦ hB).mul_left (2 * c ^ 2 * (1 - c) / (2 * c - 1))
  refine h1.unique (h2.congr_fun fun i => ?_)
  rw [hN, hN', ← retention_gap hc]
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, real_inner_smul_left]
  ring

omit [IsGaussian N] [IsGaussian N'] in


theorem withinTrace_pos (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : withinCovariance cell P Φ ≠ 0) : 0 < withinTrace cell P Φ := by
  obtain ⟨x, hx⟩ : ∃ x, ⟪withinCovariance cell P Φ x, x⟫ ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hw (ContinuousLinearMap.coe_injective
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (isPositive_withinCovariance cell P Φ).isSelfAdjoint).inner_map_self_eq_zero.1 h1))
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (inner_zero_right _)
  have hx1 : 0 < ⟪withinCovariance cell P Φ (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    have h1 := lt_of_le_of_ne (inner_withinCovariance_nonneg (cell := cell) (P := P) (Φ := Φ) x)
      hx.symm
    have h2 := norm_pos_iff.2 hx0
    positivity
  have h1 : Orthonormal ℝ ((↑) : ({‖x‖⁻¹ • x} : Set H) → H) := by
    refine ⟨fun e => ?_, fun e e' h => absurd (Subsingleton.elim e e') h⟩
    rw [e.2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  obtain ⟨w, b, hbw, hb⟩ := h1.exists_hilbertBasis_extension
  have _ : Countable w := countable_orthonormal b.orthonormal
  refine hx1.trans_le ?_
  have h2 := le_hasSum (hasSum_withinCovariance b hP hΦ hB)
    ⟨_, hbw (Set.mem_singleton _)⟩ fun i _ => inner_withinCovariance_nonneg _
  rwa [hb] at h2




theorem within_cell_ball_comparison (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hc : 1 / 2 < c) (hc1 : c < 1) (h0 : ∫ x, x ∂N = 0)
    (h0' : ∫ x, x ∂N' = 0)
    (hN : featureCovariance N id =
      betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ)
    (hN' : featureCovariance N' id =
      betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ) {r : ℝ}
    (hr : 0 < r) :
    normCDF N' r ≤ normCDF N r ∧ (withinCovariance cell P Φ = 0 → normCDF N' r = normCDF N r) ∧
      (withinCovariance cell P Φ ≠ 0 → normCDF N' r < normCDF N r) := by
  have h1 (x : H) : ⟪featureCovariance N id x, x⟫ ≤ ⟪featureCovariance N' id x, x⟫ := by
    rw [hN, hN']
    simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, real_inner_smul_left]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (retention_gap_nonneg hc hc1.le)
      (inner_withinCovariance_nonneg x))
  refine ⟨normCDF_le_of_minMax h0 h0' h1 hr.le, fun hw => ?_, fun hw => ?_⟩
  · refine le_antisymm (normCDF_le_of_minMax h0 h0' h1 hr.le)
      (normCDF_le_of_minMax h0' h0 (fun x => le_of_eq ?_) hr.le)
    rw [hN, hN', hw, smul_zero, smul_zero]
  · refine normCDF_lt_of_minMax h0 h0' h1 ?_ hr
    have h2 := trace_gap hP hΦ hB hc h0 h0' hN hN'
    have h3 : 0 < 2 * c ^ 2 * (1 - c) / (2 * c - 1) := by
      rw [← retention_gap hc]
      exact sub_pos.2 (retention_gap_pos hc hc1)
    linarith [mul_pos h3 (withinTrace_pos hP hΦ hB hw)]



theorem within_cell_quantile_comparison (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hc : 1 / 2 < c) (hc1 : c < 1)
    (h0 : ∫ x, x ∂N = 0) (h0' : ∫ x, x ∂N' = 0) (hd : N ≠ Measure.dirac 0)
    (hN : featureCovariance N id =
      betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ)
    (hN' : featureCovariance N' id =
      betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    normCDF N' (normQuantile N α) ≤ 1 - α ∧
      (normCDF N' (normQuantile N α) < 1 - α ↔ withinCovariance cell P Φ ≠ 0) := by
  obtain ⟨h1, h2, h3⟩ := within_cell_ball_comparison hP hΦ hB hc hc1 h0 h0' hN hN'
    (normQuantile_pos h0 hd hα)
  rw [normCDF_normQuantile h0 hd hα] at h1 h2 h3
  exact ⟨h1, fun h4 h5 => h4.ne (h2 h5), h3⟩

end WithinCell

end CovarianceLoss.CellStreams
