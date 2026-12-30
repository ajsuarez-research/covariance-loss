import CovarianceLoss.Intervention.ExactMeanSquare
import CovarianceLoss.Intervention.LocalSmoothing
import CovarianceLoss.Intervention.ShiftedCentering
import CovarianceLoss.Intervention.WeightedSum
import CovarianceLoss.Intervention.WindowMass















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

universe u

section Drift

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure E}
  [IsProbabilityMeasure P] {f : E → ℝ} {B a : ℝ} (R : HarmonicRule E a) {d : ℕ → ℝ}

omit [StandardBorelSpace E] [Nonempty E] in


theorem tendsto_measure_escape_of_drift (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {φ : ℕ → ℕ}
    (hc : Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P)
      {ω | 1 ≤ |√(φ k) * (∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω)) -
        empMean f (φ k) (samplePrefix (φ k) ω)) - d (φ k)|}) atTop (𝓝 0))
    (hd : Tendsto (fun k => |d (φ k)|) atTop atTop) (K : ℝ) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P)
      {ω | |√(φ k) * (∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω)) - ∫ y, f y ∂P)| ≤ K})
        atTop (𝓝 0) := by
  have h2 : Tendsto (fun k => ENNReal.ofReal (√Var[f; P] / (|d (φ k)| - K - 1))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => |d (φ k)| - K - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ hd)
    simpa using ENNReal.tendsto_ofReal (h3.const_div_atTop √Var[f; P])
  have h4 := hc.add h2
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hd.eventually_gt_atTop (K + 1)] with k hk
  have ht : 0 < |d (φ k)| - K - 1 := by linarith
  obtain ⟨hXi, hX⟩ := integral_abs_empMean_sub_le (P := P) hf hB (φ k)
  have h5 : (Measure.infinitePi fun _ : ℕ => P) {ω | |d (φ k)| - K - 1 ≤
      |√(φ k) * (empMean f (φ k) (samplePrefix (φ k) ω) - ∫ y, f y ∂P)|} ≤
        ENNReal.ofReal (√Var[f; P] / (|d (φ k)| - K - 1)) := by
    have h6 := mul_meas_ge_le_integral_of_nonneg (ae_of_all (Measure.infinitePi fun _ : ℕ => P)
      fun ω => abs_nonneg (√(φ k) * (empMean f (φ k) (samplePrefix (φ k) ω) - ∫ y, f y ∂P)))
      hXi.abs (|d (φ k)| - K - 1)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ ht, mul_comm]
    exact h6.trans hX
  refine le_trans ?_ (add_le_add le_rfl h5)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_ofPred_eq] at hω
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hcon
  obtain ⟨h7, h8⟩ := hcon
  set q := ∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω))
  set e := empMean f (φ k) (samplePrefix (φ k) ω)
  have h9 : d (φ k) = √(φ k) * (q - ∫ y, f y ∂P) - √(φ k) * (e - ∫ y, f y ∂P) -
      (√(φ k) * (q - e) - d (φ k)) := by ring
  have h10 := abs_sub (√(φ k) * (q - ∫ y, f y ∂P) - √(φ k) * (e - ∫ y, f y ∂P))
    (√(φ k) * (q - e) - d (φ k))
  have h11 := abs_sub (√(φ k) * (q - ∫ y, f y ∂P)) (√(φ k) * (e - ∫ y, f y ∂P))
  rw [← h9] at h10
  linarith

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P] in


theorem tendsto_measure_centering_escape
    (hc : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | 1 ≤ |√n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) - d n|}) atTop (𝓝 0))
    (hd : Tendsto (fun n => |d n|) atTop atTop) (K : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | |√n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω))| ≤ K}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hd.eventually_ge_atTop (K + 1)] with n hn
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  have h1 := abs_sub_abs_le_abs_sub (d n) (√n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
    empMean f n (samplePrefix n ω)))
  rw [abs_sub_comm] at h1
  linarith

variable (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hσ : 0 < Var[f; P])
  (hW : VanishesInProbability P fun n x =>
    wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x) (gaussianReal 0 Var[f; P].toNNReal))
  (hc : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
    {ω | η ≤ |√n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
      empMean f n (samplePrefix n ω)) - d n|}) atTop (𝓝 0))
  {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)

include ha hf hB hσ hW hc hα





theorem tendsto_coverage_sub_shiftedMass :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α} -
        shiftedMass α (d n / √Var[f; P])) atTop (𝓝 0) := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.2 hσ
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, ⟨b, hb⟩ | hb⟩ := exists_subseq_tendsto_or fun k => d (φ k)
  · refine ⟨ψ, ?_⟩
    have hφψ : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.comp hψ.tendsto_atTop
    have h1 := tendsto_coverage_of_shift R ha hf hB hσ hW hφψ (b := b) (fun η hη => ?_) hα
    · rw [gaussianReal_Icc_eq_shiftedMass hα] at h1
      have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
      rw [ENNReal.toReal_ofReal (shiftedMass_nonneg hα _)] at h2
      have h3 := h2.sub (((continuous_shiftedMass α).tendsto _).comp (hb.div_const √Var[f; P]))
      rw [sub_self] at h3
      exact h3
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((hc (η / 2) (half_pos hη)).comp hφψ) (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [(tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 hb)).2 _
        (half_pos hη)] with k hk
      refine measure_mono fun ω hω => ?_
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [Real.norm_eq_abs] at hk
      have h2 := abs_sub_le (√(φ (ψ k)) * (∫ y, f y ∂(R.opinion (φ (ψ k))
        (samplePrefix (φ (ψ k)) ω)) - empMean f (φ (ψ k)) (samplePrefix (φ (ψ k)) ω)))
          (d (φ (ψ k))) b
      linarith
  · refine ⟨ψ, ?_⟩
    have hφψ : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.comp hψ.tendsto_atTop
    have h1 := tendsto_coverage_zero_of_escape R ha hf hB hσ hW hφψ
      (tendsto_measure_escape_of_drift R hf hB ((hc 1 one_pos).comp hφψ) hb) hα
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have h3 : Tendsto (fun k => |d (φ (ψ k)) / √Var[f; P]|) atTop atTop := by
      refine (hb.atTop_div_const hs).congr fun k => ?_
      rw [abs_div, abs_of_pos hs]
    have h4 := h2.sub (tendsto_shiftedMass_zero hα h3)
    rw [ENNReal.toReal_zero, sub_self] at h4
    exact h4

end Drift

section Limit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure E}
  [IsProbabilityMeasure P] {f : E → ℝ} {B a : ℝ} (R : HarmonicRule E a)




theorem vanishes_wassersteinTwo_of_loss (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hV : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => Var[f; R.opinion n (samplePrefix n ω)]) atTop (𝓝 Var[f; P]))
    (hΩ : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.futureLoss f n (samplePrefix n ω)) atTop (𝓝 0)) :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω)) (gaussianReal 0 Var[f; P].toNNReal))
        atTop (𝓝 0)) ∧
    VanishesInProbability P fun n x => wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x)
      (gaussianReal 0 Var[f; P].toNNReal) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hv : ((Var[f; P].toNNReal : NNReal) : ℝ) = Var[f; P] :=
    Real.coe_toNNReal _ (variance_nonneg _ _)
  have hvB : ((Var[f; P].toNNReal : NNReal) : ℝ) ≤ B ^ 2 := by
    rw [hv, ← featureVariance_eq_variance (memLp_two_of_abs_le hf hB)]
    exact featureVariance_le hB P
  have h3 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω))
        (gaussianReal 0 Var[f; P].toNNReal)) atTop (𝓝 0) := by
    filter_upwards [hV, hΩ] with ω h1 h2
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_lt ha.le
      (fun n x => R.terminalBounds ha hf hB n x) hvB hε
    filter_upwards [eventually_ge_atTop N,
      (tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 h1)).2 δ hδ,
      h2.eventually_le_const hδ] with n hn h4 h5
    exact (hN n hn _ (by rw [hv]; exact h4.le) h5).le
  refine ⟨h3, vanishesInProbability_of_ae (fun n => ?_) h3⟩
  exact Measurable.comp
    (g := fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
      wassersteinTwo (z.1 : Measure ℝ) (z.2 : Measure ℝ))
    (f := fun x => (((R.terminalLaw f n x).map fun y =>
      √n * (y - ∫ z, z ∂(R.terminalLaw f n x))).toProbabilityMeasure,
        (gaussianReal 0 Var[f; P].toNNReal).toProbabilityMeasure))
    measurable_wassersteinTwo
    ((measurable_rescale _ (√n) (measurable_kernel_mean _)).prodMk measurable_const)




theorem MovesAtMost.vanishes_wassersteinTwo {R : HarmonicRule E a} {w : ℕ → ℝ}
    (h : MovesAtMost R f w) (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hw : ∀ n, 0 ≤ w n) (hw0 : Tendsto w atTop (𝓝 0)) :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω)) (gaussianReal 0 Var[f; P].toNNReal))
        atTop (𝓝 0)) ∧
    VanishesInProbability P fun n x => wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x)
      (gaussianReal 0 Var[f; P].toNNReal) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary E))
  have hces : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / n) atTop (𝓝 0) :=
    hw0.cesaro.congr fun n => by rw [div_eq_inv_mul]
  have hces' : Tendsto (fun n : ℕ => (∑ i ∈ range n, 2 * B * w i) / n) atTop (𝓝 0) := by
    simpa only [← mul_sum, mul_div_assoc, mul_zero] using hces.const_mul (2 * B)
  have hsq : MovesAtMost R (fun y => f y ^ 2) fun n => 2 * B * w n :=
    h.of_le hf.stronglyMeasurable hB fun y z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_sub_sq, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hB y, hB z]))
        (abs_nonneg _)
  refine vanishes_wassersteinTwo_of_loss R ha hf hB ?_ (ae_of_all _ fun ω => ?_)
  · filter_upwards [h.ae_tendsto_opinion P ha.le hf hB hw hces,
      hsq.ae_tendsto_opinion P ha.le (hf.pow_const 2) (C := B ^ 2) (fun y => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2)
        (fun n => mul_nonneg (by positivity) (hw n)) hces'] with ω h1 h2
    have h3 (p : Measure E) [IsProbabilityMeasure p] :
        Var[f; p] = ∫ y, f y ^ 2 ∂p - (∫ y, f y ∂p) ^ 2 :=
      variance_eq_sub (memLp_two_of_abs_le hf hB)
    simp only [h3]
    exact h2.sub (h1.pow 2)
  · have h1 : (fun y => ⟪(1 : ℝ), f y⟫) = f := by
      funext y
      simp
    refine squeeze_zero (fun n => ?_) (fun n => ?_)
      (h.tendsto_featureLoss ha.le hf.stronglyMeasurable hB hw0 ω)
    · exact (R.terminalBounds ha hf hB n (samplePrefix n ω)).loss_nonneg
    · have h2 := R.futureLoss_inner_le ha.le hf.stronglyMeasurable hB (1 : ℝ) n (samplePrefix n ω)
      rwa [h1, norm_one, one_pow, one_mul] at h2

end Limit

section Nested

variable {E : Type u} [MeasurableSpace E] {Q₀ P : Measure E} [IsProbabilityMeasure Q₀]
  [IsProbabilityMeasure P] {K : ℕ → Kernel E E} [∀ i, IsMarkovKernel (K i)] {a B : ℝ} {f : E → ℝ}

 
noncomputable def meanDrift (P : Measure E) (K : ℕ → Kernel E E) (f : E → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  √n / (a + n) * ∑ i ∈ range n, ∫ y, kernelDisplacement K f i y ∂P




theorem integral_sq_centering_sub_meanDrift_le (ha : 0 < a) (hK : NestedKernels Q₀ K)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (√n * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
        empiricalMean f n (samplePrefix n ω)) - meanDrift P K f a n) ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      6 * a ^ 2 * B ^ 2 / n +
        2 * ((∑ i ∈ range n, ∫ y, kernelDisplacement K f i y ^ 2 ∂P) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have han : (0 : ℝ) < a + n := by positivity
  set m : ℕ → ℝ := fun i => ∫ y, kernelDisplacement K f i y ∂P with hm
  have hR (i : ℕ) : MemLp (kernelDisplacement K f i) 2 P :=
    MemLp.of_bound (measurable_kernelDisplacement hf i).aestronglyMeasurable (2 * B)
      (ae_of_all _ (abs_kernelDisplacement_le hB i))
  have hfL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hD (i : ℕ) : MemLp (fun y => kernelDisplacement K f i y - a / n * f y) 2 P :=
    (hR i).sub (hfL.const_mul _)
  have hDm (i : ℕ) : Measurable fun y => kernelDisplacement K f i y - a / n * f y :=
    (measurable_kernelDisplacement hf i).sub (hf.const_mul _)
  have h1 := integral_sq_const_add_sum (P := P)
    (ζ := fun i y => kernelDisplacement K f i y - a / n * f y - m i)
    (fun i => (hDm i).sub_const _) (fun i => (hD i).sub (memLp_const _)) (a * ∫ y, f y ∂Q₀) n
  have h2 (ω : ℕ → E) : (√n * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω)) - meanDrift P K f a n) ^ 2 =
        n / (a + n) ^ 2 * (a * ∫ y, f y ∂Q₀ +
          ∑ i ∈ range n, (kernelDisplacement K f i (ω i) - a / n * f (ω i) - m i)) ^ 2 := by
    rw [sum_sub_distrib, ← add_sub_assoc, ← centering_eq_sum ha hK hf hB hn ω, meanDrift]
    generalize ∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω) = D
    have h3 : √n * D - √n / (a + n) * ∑ i ∈ range n, m i =
        √n / (a + n) * ((a + n) * D - ∑ i ∈ range n, m i) := by
      field_simp
    rw [h3, mul_pow, div_pow, Real.sq_sqrt hn0.le]
  have hmean (i : ℕ) : ∫ y, (kernelDisplacement K f i y - a / n * f y - m i) ∂P =
      -(a / n * ∫ y, f y ∂P) := by
    rw [integral_sub ((hD i).integrable (by norm_num)) (integrable_const _),
      integral_sub ((hR i).integrable (by norm_num)) ((hfL.integrable (by norm_num)).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hvar (i : ℕ) : Var[fun y => kernelDisplacement K f i y - a / n * f y - m i; P] ≤
      2 * ∫ y, kernelDisplacement K f i y ^ 2 ∂P + 2 * (a / n * B) ^ 2 := by
    rw [variance_sub_const (hDm i).aestronglyMeasurable]
    refine (variance_le_expectation_sq (hDm i).aestronglyMeasurable).trans ?_
    have h4 : ∫ y, (kernelDisplacement K f i y - a / n * f y) ^ 2 ∂P ≤
        ∫ y, (2 * kernelDisplacement K f i y ^ 2 + 2 * (a / n * B) ^ 2) ∂P := by
      refine integral_mono (hD i).integrable_sq
        (((hR i).integrable_sq.const_mul 2).add (integrable_const _)) fun y => ?_
      have h5 : (a / n * f y) ^ 2 ≤ (a / n * B) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hB y)).1 (abs_le.1 (hB y)).2)
          (sq_nonneg _)
      beta_reduce
      nlinarith [sq_nonneg (kernelDisplacement K f i y + a / n * f y)]
    refine h4.trans_eq ?_
    rw [integral_add ((hR i).integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  simp_rw [h2]
  rw [integral_const_mul, h1]
  simp_rw [hmean]
  rw [sum_const, card_range, nsmul_eq_mul]
  have h6 : a * ∫ y, f y ∂Q₀ + n * -(a / n * ∫ y, f y ∂P) =
      a * (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) := by
    field_simp
    ring
  have h7 : (a * (∫ y, f y ∂Q₀ - ∫ y, f y ∂P)) ^ 2 ≤ 4 * a ^ 2 * B ^ 2 := by
    have h8 := abs_integral_le_of_abs_le (q := Q₀) hB
    have h9 := abs_integral_le_of_abs_le (q := P) hB
    have h10 := (abs_sub (∫ y, f y ∂Q₀) (∫ y, f y ∂P)).trans (add_le_add h8 h9)
    have h11 := pow_le_pow_left₀ (abs_nonneg _) h10 2
    rw [sq_abs] at h11
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h11 (sq_nonneg a)]
  have h12 : ∑ i ∈ range n, Var[fun y => kernelDisplacement K f i y - a / n * f y - m i; P] ≤
      2 * ∑ i ∈ range n, ∫ y, kernelDisplacement K f i y ^ 2 ∂P + 2 * a ^ 2 * B ^ 2 := by
    refine (sum_le_sum fun i _ => hvar i).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have h13 : (n : ℝ) * (2 * (a / n * B) ^ 2) = 2 * a ^ 2 * B ^ 2 / n := by
      field_simp
    have h14 : 2 * a ^ 2 * B ^ 2 / n ≤ 2 * a ^ 2 * B ^ 2 :=
      div_le_self (by positivity) hn1
    linarith
  rw [h6]
  have h15 : (n : ℝ) / (a + n) ^ 2 ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith [mul_pos ha hn0]
  have h16 : 0 ≤ ∑ i ∈ range n, ∫ y, kernelDisplacement K f i y ^ 2 ∂P :=
    sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _
  have h17 : 0 ≤ ∑ i ∈ range n, Var[fun y => kernelDisplacement K f i y - a / n * f y - m i; P] :=
    sum_nonneg fun i _ => variance_nonneg _ _
  refine (mul_le_mul_of_nonneg_right h15 (add_nonneg (sq_nonneg _) h17)).trans ?_
  have h18 := mul_le_mul_of_nonneg_left (add_le_add h7 h12) (by positivity : (0 : ℝ) ≤ 1 / n)
  refine h18.trans_eq ?_
  ring

end Nested

section NestedCoverage

variable {E : Type u} [MeasurableSpace E] {Q₀ P : Measure E} [IsProbabilityMeasure Q₀]
  [IsProbabilityMeasure P] {K : ℕ → Kernel E E} [∀ i, IsMarkovKernel (K i)] {a B : ℝ} {f : E → ℝ}

 
theorem tendsto_integral_sq_centering_sub_meanDrift (ha : 0 < a) (hK : NestedKernels Q₀ K)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hR : Tendsto (fun i => ∫ y, kernelDisplacement K f i y ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ ω, (√n * (∫ y, f y ∂((nestedRule ha hK).opinion n
      (samplePrefix n ω)) - empiricalMean f n (samplePrefix n ω)) - meanDrift P K f a n) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 6 * a ^ 2 * B ^ 2 / n +
      2 * ((∑ i ∈ range n, ∫ y, kernelDisplacement K f i y ^ 2 ∂P) / n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (∑ i ∈ range n, ∫ y, kernelDisplacement K f i y ^ 2 ∂P) / n)
        atTop (𝓝 0) := hR.cesaro.congr fun n => by rw [div_eq_inv_mul]
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (6 * a ^ 2 * B ^ 2)).add (h2.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact integral_sq_centering_sub_meanDrift_le ha hK hf hB hn

 
theorem tendsto_measure_centering_sub_meanDrift (ha : 0 < a) (hK : NestedKernels Q₀ K)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hR : Tendsto (fun i => ∫ y, kernelDisplacement K f i y ^ 2 ∂P) atTop (𝓝 0)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω | η ≤ |√n *
      (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) - meanDrift P K f a n|}) atTop (𝓝 0) := by
  have h1 (n : ℕ) : MemLp (fun ω : ℕ → E => √n * (∫ y, f y ∂((nestedRule ha hK).opinion n
      (samplePrefix n ω)) - empiricalMean f n (samplePrefix n ω)) - meanDrift P K f a n) 2
        (Measure.infinitePi fun _ : ℕ => P) :=
    (Mixture.memLp_centering (nestedRule ha hK) hf.stronglyMeasurable hB n).sub (memLp_const _)
  have h2 := tendstoInMeasure_of_tendsto_integral_sq h1 (by
    simpa only [Real.norm_eq_abs, sq_abs] using
      tendsto_integral_sq_centering_sub_meanDrift ha hK hf hB hR)
  refine ((tendstoInMeasure_iff_norm.1 h2) η hη).congr fun n => ?_
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  rfl

 
theorem tendsto_integral_sq_centering_atTop (ha : 0 < a) (hK : NestedKernels Q₀ K)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hR : Tendsto (fun i => ∫ y, kernelDisplacement K f i y ^ 2 ∂P) atTop (𝓝 0))
    (hd : Tendsto (fun n => |meanDrift P K f a n|) atTop atTop) :
    Tendsto (fun n : ℕ => ∫ ω, (√n * (∫ y, f y ∂((nestedRule ha hK).opinion n
      (samplePrefix n ω)) - empiricalMean f n (samplePrefix n ω))) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop atTop := by
  have h1 := tendsto_integral_sq_centering_sub_meanDrift ha hK hf hB hR
  have h2 : Tendsto (fun n => |meanDrift P K f a n| ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hd).atTop_div_const two_pos
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_right_of_le' atTop (-1) h2
    ((h1.eventually_le_const one_pos).mono fun n hn => neg_le_neg hn))
  have h3 : MemLp (fun ω : ℕ → E => √n * (∫ y, f y ∂((nestedRule ha hK).opinion n
      (samplePrefix n ω)) - empiricalMean f n (samplePrefix n ω))) 2
        (Measure.infinitePi fun _ : ℕ => P) :=
    Mixture.memLp_centering (nestedRule ha hK) hf.stronglyMeasurable hB n
  have h5 : MemLp (fun ω : ℕ → E => √n * (∫ y, f y ∂((nestedRule ha hK).opinion n
      (samplePrefix n ω)) - empiricalMean f n (samplePrefix n ω)) - meanDrift P K f a n) 2
        (Measure.infinitePi fun _ : ℕ => P) := h3.sub (memLp_const _)
  have h4 : ∫ _ω : ℕ → E, meanDrift P K f a n ^ 2 / 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∫ ω, ((√n * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
        empiricalMean f n (samplePrefix n ω))) ^ 2 +
          (√n * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
            empiricalMean f n (samplePrefix n ω)) - meanDrift P K f a n) ^ 2)
              ∂(Measure.infinitePi fun _ : ℕ => P) := by
    refine integral_mono (integrable_const _)
      (h3.integrable_sq.add h5.integrable_sq) fun ω => ?_
    beta_reduce
    generalize √n * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω)) = t
    nlinarith [sq_nonneg (2 * t - meanDrift P K f a n)]
  rw [integral_const, probReal_univ, one_smul,
    integral_add h3.integrable_sq h5.integrable_sq] at h4
  rw [sq_abs]
  linarith

 
theorem tendsto_integral_sq_kernelDisplacement {ha : 0 < a} {hK : NestedKernels Q₀ K}
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {w : ℕ → ℝ}
    (h : MovesAtMost (nestedRule ha hK) f w) (hw : ∀ n, 0 ≤ w n) (hw0 : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun i => ∫ y, kernelDisplacement K f i y ^ 2 ∂P) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => integral_nonneg fun y => sq_nonneg _) (fun i => ?_)
    (by simpa using hw0.pow 2 : Tendsto (fun i => w i ^ 2) atTop (𝓝 0))
  have h2 : ∫ y, kernelDisplacement K f i y ^ 2 ∂P ≤ ∫ _y, w i ^ 2 ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (h.norm_displacement_le hf.stronglyMeasurable hB hw i (fun _ => y) y) 2
  rwa [integral_const, probReal_univ, one_smul] at h2

variable [StandardBorelSpace E] [Nonempty E]





theorem tendsto_coverage_nestedRule (ha : 0 < a) (hK : NestedKernels Q₀ K) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hσ : 0 < Var[f; P]) {w : ℕ → ℝ}
    (h : MovesAtMost (nestedRule ha hK) f w) (hw : ∀ n, 0 ≤ w n) (hw0 : Tendsto w atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed ((nestedRule ha hK).terminalLaw f n (samplePrefix n ω)) α} -
        shiftedMass α (meanDrift P K f a n / √Var[f; P])) atTop (𝓝 0) :=
  tendsto_coverage_sub_shiftedMass (nestedRule ha hK) ha hf hB hσ
    (h.vanishes_wassersteinTwo ha hf hB hw hw0).2
    (fun _ hη => tendsto_measure_centering_sub_meanDrift ha hK hf hB
      (tendsto_integral_sq_kernelDisplacement hf hB h hw hw0) hη) hα

end NestedCoverage

end CovarianceLoss.Intervention
