import CovarianceLoss.GaussianInterval.SamplingCoverage
import CovarianceLoss.Intervention.Coverage
import CovarianceLoss.SpectralCollapse.CredibleBall













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section Trapping

 
theorem exists_gaussianReal_closedBall_lt {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ gaussianReal 0 v (Metric.closedBall 0 ε) < δ := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 := tendsto_measure_biInter_gt (μ := gaussianReal 0 v) (a := (0 : ℝ))
    (s := fun r : ℝ => Metric.closedBall (0 : ℝ) r)
    (fun r _ => measurableSet_closedBall.nullMeasurableSet)
    (fun i j _ hij => Metric.closedBall_subset_closedBall hij) ⟨1, one_pos, measure_ne_top _ _⟩
  have h2 : ⋂ r > (0 : ℝ), Metric.closedBall (0 : ℝ) r = {0} := by
    rw [Metric.biInter_gt_closedBall, Metric.closedBall_zero]
  rw [h2, measure_singleton] at h1
  obtain ⟨ε, h3, h4⟩ := ((h1.eventually_lt_const hδ).and self_mem_nhdsWithin).exists
  exact ⟨ε, h4, h3⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]




theorem tendsto_measure_zero_of_trapped {X : ℕ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : TendstoInDistribution X atTop id (fun _ => μ) (gaussianReal 0 v)) {S : ℕ → Set Ω}
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ → Set Ω, Tendsto (fun n => μ (T n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω ∈ S n, ω ∉ T n → |X n ω| ≤ ε) :
    Tendsto (fun n => μ (S n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨ε, hε, hball⟩ := exists_gaussianReal_closedBall_lt hv hδ2
  obtain ⟨T, hT, hS⟩ := h ε hε
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto
    (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := ε))
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at hlim
  filter_upwards [hS, eventually_lt_of_limsup_lt (hlim.trans_lt hball),
    hT.eventually_le_const hδ2] with n h1 h2 h3
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) measurableSet_closedBall] at h2
  have h4 : S n ⊆ T n ∪ X n ⁻¹' Metric.closedBall 0 ε := fun ω hω => by
    by_cases hωT : ω ∈ T n
    · exact Or.inl hωT
    · refine Or.inr ?_
      rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact h1 ω hω hωT
  calc μ (S n) ≤ μ (T n) + μ (X n ⁻¹' Metric.closedBall 0 ε) :=
        (measure_mono h4).trans (measure_union_le _ _)
    _ ≤ δ / 2 + δ / 2 := add_le_add h3 h2.le
    _ = δ := ENNReal.add_halves δ



theorem equalTailed_subset_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] {c ε α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (h : ν.real {y | ε < |y - c|} < α / 2) :
    equalTailed ν α ⊆ Icc (c - ε) (c + ε) := by
  have hα1 : 0 < α / 2 := half_pos hα.1
  have hα2 : α / 2 < 1 := by linarith [hα.2]
  refine Icc_subset_Icc ?_ ?_
  · by_contra hcon
    rw [not_le] at hcon
    have h1 := (lawQuantile_le_iff ν hα1 hα2).1 le_rfl
    refine (h1.trans (measureReal_mono fun y hy => ?_)).not_gt h
    have h2 : y ≤ lawQuantile ν (α / 2) := hy
    change ε < |y - c|
    rw [lt_abs]
    exact Or.inr (by linarith)
  · refine (lawQuantile_le_iff ν (by linarith [hα.2]) (by linarith)).2 ?_
    have h1 : (Iic (c + ε))ᶜ ⊆ {y | ε < |y - c|} := fun y hy => by
      rw [mem_compl_iff, mem_Iic, not_le] at hy
      change ε < |y - c|
      rw [lt_abs]
      exact Or.inl (by linarith)
    have h2 := (measureReal_mono (μ := ν) h1).trans_lt h
    rw [probReal_compl_eq_one_sub measurableSet_Iic] at h2
    linarith

end Trapping

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (P : Measure E) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]



def TerminalConcentrates (Φ : E → H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ConvergesInProbability P (fun n x => (continuation (R.future n) x).real
    {y | ε < √n * ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖}) 0

variable {R P} [CompleteSpace H] {Φ : E → H} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem credibleRadius_le (hΦ : StronglyMeasurable Φ) {α ε : ℝ} (hε : 0 ≤ ε) {n : ℕ}
    {x : Fin n → E} (h : (continuation (R.future n) x).real
      {y | ε < ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖} ≤ α) :
    R.credibleRadius Φ α n x ≤ ε := by
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨hε, ?_⟩
  have hm : MeasurableSet {y | ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ≤ ε} :=
    measurableSet_le ((R.stronglyMeasurable_terminalFeature hΦ n x).sub
      stronglyMeasurable_const).norm.measurable measurable_const
  have h1 : {y | ε < ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖} =
      {y | ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ≤ ε}ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [h1, probReal_compl_eq_one_sub hm] at h
  linarith

variable [IsProbabilityMeasure P] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem real_terminalLaw_inner_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (ℓ : H) {ε : ℝ} (n : ℕ) (x : Fin n → E) :
    (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n x).real
        {z | ‖ℓ‖ * ε < |z - ⟪ℓ, ∫ y, Φ y ∂R.opinion n x⟫|} ≤
      (continuation (R.future n) x).real
        {y | ε < ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖} := by
  have hm := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have hi := integrable_of_norm_le hΦ hB (R.opinion n x)
  rw [R.terminalLaw_inner_eq ha.le hΦ hB ℓ n x (R.tendsto_terminalFeature ha n x hΦ hi),
    map_measureReal_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
  refine measureReal_mono fun y hy => ?_
  have h1 : ‖ℓ‖ * ε < |⟪ℓ, R.terminalFeature Φ n x y⟫ - ⟪ℓ, ∫ z, Φ z ∂R.opinion n x⟫| := hy
  rw [← inner_sub_right] at h1
  have h2 := h1.trans_le (abs_real_inner_le_norm _ _)
  exact lt_of_mul_lt_mul_left h2 (norm_nonneg ℓ)

section Collapse

variable (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
  (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
    (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))) atTop 0)
  (hθ : R.TerminalConcentrates P Φ)

include hΦ hB hc hθ

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem tendsto_measure_credibleBall_zero_of_direction {ℓ : H}
    (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop (𝓝 0) := by
  refine tendsto_measure_zero_of_trapped (Real.toNNReal_pos.2 hℓ).ne'
    (Intervention.Mixture.tendstoInDistribution_inner_of_centering R hΦ hB hc ℓ HasLaw.id)
    fun ε hε => ?_
  have hℓ1 : 0 < ‖ℓ‖ + 1 := by positivity
  refine ⟨_, hθ (ε / (‖ℓ‖ + 1)) (by positivity) (ENNReal.ofReal α) (ENNReal.ofReal_pos.2 hα), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn ω hω hT
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set x := samplePrefix n ω with hx
  set θ := ∫ z, Φ z ∂R.opinion n x with hθdef
  rw [not_le, sub_zero, ENNReal.ofReal_lt_ofReal_iff hα,
    abs_of_nonneg measureReal_nonneg] at hT
  have hset : {y | ε / (‖ℓ‖ + 1) < √n * ‖R.terminalFeature Φ n x y - θ‖} =
      {y | ε / (‖ℓ‖ + 1) / √n < ‖R.terminalFeature Φ n x y - θ‖} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [div_lt_iff₀ hsn, mul_comm]
  rw [hset] at hT
  have h1 : ‖∫ y, Φ y ∂P - θ‖ ≤ ε / (‖ℓ‖ + 1) / √n :=
    (show ‖∫ y, Φ y ∂P - θ‖ ≤ R.credibleRadius Φ α n x from hω).trans
      (credibleRadius_le hΦ (by positivity) hT.le)
  rw [norm_sub_rev] at h1
  rw [abs_mul, abs_of_pos hsn]
  calc √n * |⟪ℓ, θ - ∫ y, Φ y ∂P⟫| ≤ √n * (‖ℓ‖ * (ε / (‖ℓ‖ + 1) / √n)) := by
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hsn.le
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg ℓ)
    _ = ε * (‖ℓ‖ / (‖ℓ‖ + 1)) := by
        field_simp
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [div_le_one hℓ1]
        linarith
    _ = ε := mul_one ε

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem tendsto_measure_credibleBall_zero (hC : featureCovariance P Φ ≠ 0) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop (𝓝 0) := by
  have hpos := featureCovariance_positive P Φ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : H, 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫ := by
    by_contra hcon
    push Not at hcon
    refine hC (ContinuousLinearMap.coe_injective
      ((hpos.isSymmetric.inner_map_self_eq_zero).1 fun ℓ => ?_))
    rw [ContinuousLinearMap.coe_coe]
    refine le_antisymm ?_ (hpos.inner_nonneg_left ℓ)
    rw [real_inner_comm]
    exact hcon ℓ
  exact tendsto_measure_credibleBall_zero_of_direction hΦ hB hc hθ hℓ hα



theorem tendsto_measure_equalTailed_zero (ha : 0 < a) {ℓ : H}
    (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈
      equalTailed (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop (𝓝 0) := by
  have hmk := R.isMarkovKernel_terminalLaw (f := fun y => ⟪ℓ, Φ y⟫)
    (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have hα2 : 0 < α / 2 := half_pos hα.1
  refine tendsto_measure_zero_of_trapped (Real.toNNReal_pos.2 hℓ).ne'
    (Intervention.Mixture.tendstoInDistribution_inner_of_centering R hΦ hB hc ℓ HasLaw.id)
    fun ε hε => ?_
  have hℓ1 : 0 < ‖ℓ‖ + 1 := by positivity
  refine ⟨_, hθ (ε / (‖ℓ‖ + 1)) (by positivity) (ENNReal.ofReal (α / 2))
    (ENNReal.ofReal_pos.2 hα2), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn ω hω hT
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set x := samplePrefix n ω with hx
  set θ := ∫ z, Φ z ∂R.opinion n x with hθdef
  rw [not_le, sub_zero, ENNReal.ofReal_lt_ofReal_iff hα2,
    abs_of_nonneg measureReal_nonneg] at hT
  have hset : {y | ε / (‖ℓ‖ + 1) < √n * ‖R.terminalFeature Φ n x y - θ‖} =
      {y | ε / (‖ℓ‖ + 1) / √n < ‖R.terminalFeature Φ n x y - θ‖} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [div_lt_iff₀ hsn, mul_comm]
  rw [hset] at hT
  have h1 := equalTailed_subset_Icc (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n x) hα
    ((real_terminalLaw_inner_le ha hΦ hB ℓ n x).trans_lt hT) hω
  have h2 : |⟪ℓ, θ - ∫ y, Φ y ∂P⟫| ≤ ‖ℓ‖ * (ε / (‖ℓ‖ + 1) / √n) := by
    rw [inner_sub_right, abs_sub_comm, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  rw [abs_mul, abs_of_pos hsn]
  calc √n * |⟪ℓ, θ - ∫ y, Φ y ∂P⟫| ≤ √n * (‖ℓ‖ * (ε / (‖ℓ‖ + 1) / √n)) :=
        mul_le_mul_of_nonneg_left h2 hsn.le
    _ = ε * (‖ℓ‖ / (‖ℓ‖ + 1)) := by
        field_simp
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [div_le_one hℓ1]
        linarith
    _ = ε := mul_one ε

end Collapse

section SecondMoment



theorem real_terminal_error_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : Fin n → E) :
    (continuation (R.future n) x).real
        {y | ε < √n * ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖} ≤
      (ε ^ 2)⁻¹ * (n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x) := by
  have hi : MemLp Φ 2 (R.opinion n x) := memLp_two_of_norm_le hΦ hB _
  rw [← R.integral_norm_sq_terminalFeature ha hΦ n x hi, ← div_eq_inv_mul, le_div_iff₀
    (by positivity), mul_comm]
  set μ := continuation (R.future n) x with hμ
  have hZm : StronglyMeasurable fun y => R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x :=
    (R.stronglyMeasurable_terminalFeature hΦ n x).sub stronglyMeasurable_const
  have hbound : ∀ᵐ y ∂μ, ‖R.terminalFeature Φ n x y‖ ≤ B := by
    filter_upwards [R.tendsto_terminalFeature ha n x hΦ (hi.integrable one_le_two)] with y hy
    refine le_of_tendsto' hy.norm fun k => ?_
    have h1 := norm_integral_le_of_norm_le_const (μ := R.future n k (withStart x k y))
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h1
  have hint : Integrable
      (fun y => ‖√n • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)‖ ^ 2) μ := by
    refine Integrable.of_bound (((hZm.const_smul _).norm.pow 2).aestronglyMeasurable)
      ((√n * (B + B)) ^ 2) ?_
    have h1 : ‖∫ z, Φ z ∂R.opinion n x‖ ≤ B := by
      have h := norm_integral_le_of_norm_le_const (μ := R.opinion n x) (ae_of_all _ hB)
      rwa [probReal_univ, mul_one] at h
    filter_upwards [hbound] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hy h1)) (Real.sqrt_nonneg _)) 2
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun y => sq_nonneg _) hint (ε ^ 2))
  have h1 : ε < √n * ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ := hy
  rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact pow_le_pow_left₀ hε.le h1.le 2

omit [IsProbabilityMeasure P] in
 
theorem TerminalConcentrates.of_second_moment (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (h : ConvergesInProbability P (fun n x =>
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x) 0) :
    R.TerminalConcentrates P Φ := by
  intro ε hε
  refine VanishesInProbability.of_le_const_mul (c := ENNReal.ofReal (ε ^ 2)⁻¹) h
    ENNReal.ofReal_ne_top (Eventually.of_forall fun n x => ?_)
  rw [sub_zero, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg measureReal_nonneg]
  exact (real_terminal_error_le ha hΦ hB hε n x).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

end SecondMoment

end HarmonicRule

end CovarianceLoss.GaussianInterval
