import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.Intervention.Coverage












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ}

 
theorem tendsto_measure_empMean_Icc (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (s t : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | √n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) ∈ Icc s t}) atTop
        (𝓝 (gaussianReal 0 Var[f; P].toNNReal (Icc s t))) := by
  have hna := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.mpr hσ).ne'
  have h1 := (isBoundedScore_score hf hB hσ).tendsto_measure_empMean hf hB (h := fun _ => 0)
    (M := 0) (by simp) (S := Icc s t) measurableSet_Icc (by
      refine measure_mono_null (t := {s, t}) (fun y hy => ?_) ((Set.toFinite _).measure_zero _)
      rcases lt_or_ge t s with hts | hst
      · rw [Icc_eq_empty (not_le.mpr hts), frontier_empty] at hy
        exact absurd hy (notMem_empty _)
      · rwa [frontier_Icc hst] at hy)
  refine h1.congr fun n => ?_
  simp only [localTilt_zero]
  exact (measure_samplePrefix P (((measurable_empMean hf n).sub_const _).const_mul _
    measurableSet_Icc)).symm



theorem Mixture.vanishes_wassersteinTwo [StandardBorelSpace E] [Nonempty E] {a : ℝ}
    {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ} (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω)) (gaussianReal 0 Var[f; P].toNNReal))
        atTop (𝓝 0)) ∧
    VanishesInProbability P fun n x => wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x)
      (gaussianReal 0 Var[f; P].toNNReal) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h1 : (fun y => ⟪(1 : ℝ), f y⟫) = f := by
    funext y
    simp
  have h2 : ⟪(1 : ℝ), featureCovariance P f 1⟫ = Var[f; P] := by
    rw [real_inner_comm,
      featureCovariance_diagonal (memLp_two_of_norm_le hf.stronglyMeasurable hB P), h1,
      featureVariance_eq_variance (memLp_two_of_abs_le hf hB)]
  have h3 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω))
        (gaussianReal 0 Var[f; P].toNNReal)) atTop (𝓝 0) := by
    filter_upwards [M.ae_tendsto_wassersteinTwo (P := P) ha hm hmn hf.stronglyMeasurable hB]
      with ω hω
    have h4 := hω 1
    rwa [h1, h2] at h4
  refine ⟨h3, vanishesInProbability_of_ae (fun n => ?_) h3⟩
  exact Measurable.comp
    (g := fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
      wassersteinTwo (z.1 : Measure ℝ) (z.2 : Measure ℝ))
    (f := fun x => (((R.terminalLaw f n x).map fun y =>
      √n * (y - ∫ z, z ∂(R.terminalLaw f n x))).toProbabilityMeasure,
        (gaussianReal 0 Var[f; P].toNNReal).toProbabilityMeasure))
    measurable_wassersteinTwo
    ((measurable_rescale _ (√n) (measurable_kernel_mean _)).prodMk measurable_const)

section Coverage

variable [StandardBorelSpace E] [Nonempty E] {a : ℝ} (R : HarmonicRule E a) {φ : ℕ → ℕ}

omit [IsProbabilityMeasure P] in
 
theorem tendsto_measure_rescaled (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hW : VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x) (gaussianReal 0 Var[f; P].toNNReal))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | δ ≤ wassersteinTwo
      ((R.terminalLaw f n (samplePrefix n ω)).map fun y => √n / √Var[f; P] *
        (y - ∫ y, f y ∂(R.opinion n (samplePrefix n ω)))) (gaussianReal 0 1)}) atTop (𝓝 0) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hs : 0 < ENNReal.ofReal √Var[f; P] := ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hσ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hW _ (ENNReal.mul_pos hs.ne' hδ.ne')) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  rw [mem_ofPred_eq] at hω ⊢
  beta_reduce
  rw [centredErrorLaw, wassersteinTwo_rescale _ hσ, R.integral_terminalLaw ha hf hB]
  exact mul_le_mul_right hω _




theorem tendsto_coverage_of_shift (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hW : VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x) (gaussianReal 0 Var[f; P].toNNReal))
    (hφ : Tendsto φ atTop atTop) {b : ℝ} (hc : ∀ η : ℝ, 0 < η →
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P)
        {ω | η ≤ |√(φ k) * (∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω)) -
          empMean f (φ k) (samplePrefix (φ k) ω)) - b|}) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f (φ k) (samplePrefix (φ k) ω)) α}) atTop
      (𝓝 (gaussianReal (b / √Var[f; P]) 1
        (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.2 hσ
  have hna := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.mpr hσ).ne'
  have hna' := nullSingletonClass_gaussianReal (μ := -(b / √Var[f; P])) one_ne_zero
  rw [← gaussianReal_neg_Icc]
  refine tendsto_coverage_of_limits (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (ν := fun k ω => R.terminalLaw f (φ k) (samplePrefix (φ k) ω))
    (c := fun k ω => ∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω)))
    (θ := fun _ _ => ∫ y, f y ∂P) (r := fun k => √(φ k) / √Var[f; P]) ?_
    (fun δ hδ => (tendsto_measure_rescaled R ha hf hB hσ hW hδ).comp hφ) (fun s t => ?_) hα
  · filter_upwards [hφ.eventually_gt_atTop 0] with k hk
    exact div_pos (Real.sqrt_pos.2 (by exact_mod_cast hk)) hs
  have hend (e η : ℝ) (hη : 0 < η) : Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P)
      {ω | η ≤ |e - √(φ k) * (∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω)) -
        empMean f (φ k) (samplePrefix (φ k) ω)) - (e - b)|}) atTop (𝓝 0) := by
    refine (hc η hη).congr fun k => ?_
    congr 1
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, abs_sub_comm, sub_sub_sub_cancel_left]
  have h1 := tendsto_measure_between (fun s t => (tendsto_measure_empMean_Icc hf hB hσ s t).comp hφ)
    (hend (-(√Var[f; P] * t))) (hend (-(√Var[f; P] * s)))
  rw [gaussianReal_Icc_sub, gaussianReal_Icc_div _ hσ] at h1
  refine h1.congr fun k => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_Icc]
  set q := ∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω))
  set e := empMean f (φ k) (samplePrefix (φ k) ω)
  have h2 : √(φ k) / √Var[f; P] * (∫ y, f y ∂P - q) =
      -(√(φ k) * (e - ∫ y, f y ∂P) + √(φ k) * (q - e)) / √Var[f; P] := by ring
  rw [h2, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

omit [IsProbabilityMeasure P] in



theorem tendsto_coverage_zero_of_escape (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hW : VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x) (gaussianReal 0 Var[f; P].toNNReal))
    (hφ : Tendsto φ atTop atTop) (hc : ∀ K : ℝ,
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P)
        {ω | |√(φ k) * (∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω)) - ∫ y, f y ∂P)| ≤ K})
          atTop (𝓝 0)) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f (φ k) (samplePrefix (φ k) ω)) α}) atTop
        (𝓝 0) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.2 hσ
  have : NullSingletonClass (0 : Measure ℝ) := ⟨fun _ => rfl⟩
  have h := tendsto_coverage_of_limits (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (ν := fun k ω => R.terminalLaw f (φ k) (samplePrefix (φ k) ω))
    (c := fun k ω => ∫ y, f y ∂(R.opinion (φ k) (samplePrefix (φ k) ω)))
    (θ := fun _ _ => ∫ y, f y ∂P) (r := fun k => √(φ k) / √Var[f; P]) (by
      filter_upwards [hφ.eventually_gt_atTop 0] with k hk
      exact div_pos (Real.sqrt_pos.2 (by exact_mod_cast hk)) hs)
    (fun δ hδ => (tendsto_measure_rescaled R ha hf hB hσ hW hδ).comp hφ) (γ := 0)
    (fun s t => ?_) hα
  · rwa [FunLike.coe_zero, Pi.zero_apply] at h
  rw [FunLike.coe_zero, Pi.zero_apply]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hc (√Var[f; P] * max |s| |t|)) (fun _ => zero_le) fun k => measure_mono fun ω hω => ?_
  rw [mem_ofPred_eq] at hω ⊢
  have h1 := abs_le_max_abs_abs hω.1 hω.2
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm (max _ _)] at h1
  rwa [abs_mul, abs_sub_comm, ← abs_mul]

end Coverage

end CovarianceLoss.Intervention
