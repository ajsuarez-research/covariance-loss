import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.GaussianInterval.SingleLevel











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

universe u



theorem lawQuantile_eq_and_continuousAt (ν : Measure ℝ) [IsProbabilityMeasure ν] {c p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hl : ∀ x < c, ν.real (Iic x) < p)
    (hr : ∀ x, c < x → p < ν.real (Iic x)) :
    lawQuantile ν p = c ∧ ContinuousAt (lawQuantile ν) p := by
  have h1 : lawQuantile ν p = c := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx => ?_)
      (le_of_forall_lt_imp_le_of_dense fun x hx => ?_)
    · exact (lawQuantile_le_iff ν hp.1 hp.2).2 (hr x hx).le
    · exact (not_le.1 fun h => (hl x hx).not_ge ((lawQuantile_le_iff ν hp.1 hp.2).1 h)).le
  refine ⟨h1, ?_⟩
  rw [ContinuousAt, h1]
  have hmem : ∀ᶠ q in 𝓝 p, q ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hp
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [hmem, eventually_gt_nhds (hl x hx)] with q hq hq1
    exact not_le.1 fun h => hq1.not_ge ((lawQuantile_le_iff ν hq.1 hq.2).1 h)
  · obtain ⟨y, hy1, hy2⟩ := exists_between hx
    filter_upwards [hmem, eventually_lt_nhds (hr y hy1)] with q hq hq1
    exact ((lawQuantile_le_iff ν hq.1 hq.2).2 hq1.le).trans_lt hy2

 
theorem gaussianReal_Icc_neg (v : ℝ≥0) (s t : ℝ) :
    gaussianReal 0 v (Icc (-t) (-s)) = gaussianReal 0 v (Icc s t) := by
  have h : gaussianReal 0 v = (gaussianReal 0 v).map fun x => -x := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_rhs => rw [h]
  rw [Measure.map_apply measurable_neg measurableSet_Icc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

section Kernels

variable {E : Type*} [MeasurableSpace E] (κ : ∀ n, Kernel (Fin n → E) ℝ)
  [∀ n, IsMarkovKernel (κ n)]

 
theorem measurable_lawQuantile_centredErrorLaw (n : ℕ) (p : ℝ) :
    Measurable fun x : Fin n → E => lawQuantile (centredErrorLaw κ n x) p := by
  have h1 : Measurable fun x : Fin n → E => (centredErrorLaw κ n x).toProbabilityMeasure :=
    measurable_rescale (κ n) (√n) (measurable_kernel_mean (κ n))
  exact Measurable.comp
    (g := fun z : ProbabilityMeasure ℝ × ℝ => lawQuantile (z.1 : Measure ℝ) z.2)
    (f := fun x => ((centredErrorLaw κ n x).toProbabilityMeasure, p)) measurable_lawQuantile
    (h1.prodMk measurable_const)

variable {P : Measure E} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]



theorem converges_lawQuantile_centredErrorLaw
    (hν : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      (centredErrorLaw κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
      (𝓝 ν.toProbabilityMeasure)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousAt (lawQuantile ν) p) :
    ConvergesInProbability P (fun n x =>
      lawQuantile (centredErrorLaw κ n x) p - lawQuantile ν p) 0 := by
  rw [convergesInProbability_iff]
  refine tendstoInMeasure_of_tendsto_ae (fun n =>
    (((measurable_lawQuantile_centredErrorLaw κ n p).sub_const _).comp
      (measurable_samplePrefix n)).aestronglyMeasurable) ?_
  filter_upwards [hν] with ω hω
  have h2 := (tendsto_lawQuantile_of_continuousAt hω hp hc).sub_const (lawQuantile ν p)
  rw [show lawQuantile ((ν.toProbabilityMeasure : ProbabilityMeasure ℝ) : Measure ℝ) p =
    lawQuantile ν p from rfl, sub_self] at h2
  exact h2

end Kernels

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {P : Measure E}
  [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}



theorem tendsto_measure_mean_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P])
    (hc : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0) (s t : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω |
      √n * (∫ y, f y ∂P - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal 0 Var[f; P].toNNReal (Icc s t))) := by
  have hV0 : Var[f; P].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hna := nullSingletonClass_gaussianReal (μ := 0) hV0
  have hclt (s t : ℝ) : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω |
      √n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal 0 Var[f; P].toNNReal (Icc s t))) := by
    have h1 := (isBoundedScore_score hf hB hv).tendsto_measure_empMean hf hB (h := fun _ => 0)
      (M := 0) (fun _ => by rw [abs_zero]) (measurableSet_Icc (a := s) (b := t)) (by
        refine measure_mono_null (t := {s, t}) (fun y hy => ?_) ((Set.toFinite _).measure_zero _)
        rcases lt_or_ge t s with hts | hst
        · rw [Icc_eq_empty (not_le.mpr hts), frontier_empty] at hy
          exact absurd hy (notMem_empty _)
        · rwa [frontier_Icc hst] at hy)
    refine h1.congr fun n => ?_
    simp only [localTilt_zero]
    exact (measure_samplePrefix P (A := {x | √n * (empMean f n x - ∫ y, f y ∂P) ∈ Icc s t})
      (measurableSet_Icc.preimage (((measurable_empMean hf n).sub_const _).const_mul _))).symm
  have hend (c η : ℝ) (hη : 0 < η) : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω |
      η ≤ |c - √n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) - c|}) atTop (𝓝 0) := by
    refine (hc.tendsto_measure_le_abs hη).congr fun n => ?_
    congr 1
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, sub_sub_cancel_left, abs_neg]
  have h2 := tendsto_measure_between hclt (hend (-t)) (hend (-s))
  rw [gaussianReal_Icc_neg] at h2
  refine h2.congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_Icc]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

variable [StandardBorelSpace E] [Nonempty E] {ν : Measure ℝ} [IsProbabilityMeasure ν]
  [∀ n, IsMarkovKernel (R.terminalLaw f n)]



theorem tendsto_coverage_of_ae_tendsto (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P])
    (hc : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0)
    (hν : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω)).toProbabilityMeasure) atTop
      (𝓝 ν.toProbabilityMeasure)) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (h1 : ContinuousAt (lawQuantile ν) (α / 2))
    (h2 : ContinuousAt (lawQuantile ν) (1 - α / 2)) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (gaussianReal 0 Var[f; P].toNNReal
        (Icc (lawQuantile ν (α / 2)) (lawQuantile ν (1 - α / 2))))) := by
  have hV0 : Var[f; P].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hna := nullSingletonClass_gaussianReal (μ := 0) hV0
  have hα1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hα2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hr : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  refine tendsto_coverage_of_quantiles (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (ν := fun n ω => R.terminalLaw f n (samplePrefix n ω))
    (c := fun n ω => ∫ y, y ∂(R.terminalLaw f n (samplePrefix n ω)))
    (θ := fun _ _ => ∫ y, f y ∂P) hr hα
    (fun η hη => (converges_lawQuantile_centredErrorLaw (R.terminalLaw f) hν hα1
      h1).tendsto_measure_le_abs hη)
    (fun η hη => (converges_lawQuantile_centredErrorLaw (R.terminalLaw f) hν hα2
      h2).tendsto_measure_le_abs hη)
    fun s t => ?_
  simp only [R.integral_terminalLaw ha hf hB]
  exact R.tendsto_measure_mean_sub hf hB hv hc s t

end HarmonicRule

end CovarianceLoss.GaussianInterval
