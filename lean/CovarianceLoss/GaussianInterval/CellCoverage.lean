import CovarianceLoss.GaussianInterval.CellLimits
import CovarianceLoss.GaussianInterval.IntervalTransfer
import CovarianceLoss.GaussianInterval.TiltedMean












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

section Score

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f φ : E → ℝ}
  {B C : ℝ}

 
theorem integral_score_mul (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) :
    ∫ y, score P f y * φ y ∂P = cov[φ, f; P] / √Var[f; P] := by
  have h1 := memLp_two_of_abs_le (q := P) hf hB
  have h2 := memLp_two_of_abs_le (q := P) hφ hC
  have h3 : Integrable (fun y => φ y * f y) P := h2.integrable_mul h1
  have h4 : Integrable (fun y => (∫ z, f z ∂P) * φ y) P :=
    (h2.integrable (by norm_num)).const_mul _
  have h5 : ∀ y, score P f y * φ y = (φ y * f y - (∫ z, f z ∂P) * φ y) / √Var[f; P] := by
    intro y
    rw [score]
    ring
  simp only [h5]
  rw [integral_div, integral_sub h3 h4, integral_const_mul, covariance_eq_sub h2 h1]
  simp only [Pi.mul_apply]
  ring

 
theorem integral_localTilt_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hσ : 0 < Var[f; P]) {n : ℕ} {c : ℝ}
    (hn : c ^ 2 * (2 * B / √Var[f; P]) ^ 2 ≤ n) :
    ∫ y, φ y ∂(localTilt P (score P f) n c) - ∫ y, f y ∂(localTilt P (score P f) n c) =
      ∫ y, φ y ∂P - ∫ y, f y ∂P +
        c * (√n)⁻¹ * ((cov[φ, f; P] - Var[f; P]) / √Var[f; P]) := by
  have hg := isBoundedScore_score hf hB hσ
  rw [hg.integral_localTilt_eq hφ hC hn, hg.integral_localTilt_eq hf hB hn,
    integral_score_mul hf hB hφ hC, integral_score_mul hf hB hf hB,
    covariance_self hf.aemeasurable]
  ring

 
theorem wassersteinTwo_rescale (ν : Measure ℝ) [IsProbabilityMeasure ν] {v : ℝ} (hv : 0 < v)
    (n : ℕ) (c : ℝ) :
    wassersteinTwo (ν.map fun y => √n * (y - c)) (gaussianReal 0 v.toNNReal) =
      ENNReal.ofReal √v *
        wassersteinTwo (ν.map fun y => √n / √v * (y - c)) (gaussianReal 0 1) := by
  have hs : 0 < √v := Real.sqrt_pos.mpr hv
  rw [← wassersteinTwo_map_const_mul _ _ hs, gaussianReal_map_const_mul,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  · congr 1
    funext y
    simp only [Function.comp_apply]
    field_simp
  · rw [mul_zero, mul_one]
    congr 1
    ext
    rw [Real.coe_toNNReal _ hv.le]
    exact (Real.sq_sqrt hv.le).symm

theorem gaussianReal_Icc_sub (β : ℝ) (v : ℝ≥0) (s t : ℝ) :
    gaussianReal 0 v (Icc (s - β) (t - β)) = gaussianReal β v (Icc s t) := by
  have h1 : gaussianReal β v = (gaussianReal 0 v).map fun x => x + β := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [h1, Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

theorem gaussianReal_Icc_div (β : ℝ) {v : ℝ} (hv : 0 < v) (s t : ℝ) :
    gaussianReal β v.toNNReal (Icc (-(√v * t)) (-(√v * s))) =
      gaussianReal (-(β / √v)) 1 (Icc s t) := by
  have hs : 0 < √v := Real.sqrt_pos.mpr hv
  have h1 : gaussianReal (-(β / √v)) 1 =
      (gaussianReal β v.toNNReal).map fun x => -(√v)⁻¹ * x := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · rw [div_eq_inv_mul]
      ring
    · ext
      push_cast
      rw [Real.coe_toNNReal _ hv.le, neg_sq, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  rw [h1, Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Icc]
  obtain ⟨y, rfl⟩ : ∃ y, x = √v * y := ⟨x / √v, by field_simp⟩
  rw [neg_mul, inv_mul_cancel_left₀ hs.ne']
  constructor <;> rintro ⟨h2, h3⟩
  · exact ⟨le_of_mul_le_mul_left (by linarith) hs, le_of_mul_le_mul_left (by linarith) hs⟩
  · have h4 := mul_le_mul_of_nonneg_left h2 hs.le
    have h5 := mul_le_mul_of_nonneg_left h3 hs.le
    constructor <;> linarith

 
theorem gaussianReal_neg_Icc (β : ℝ) (v : ℝ≥0) (z : ℝ) :
    gaussianReal (-β) v (Icc (-z) z) = gaussianReal β v (Icc (-z) z) := by
  rw [← gaussianReal_map_neg, Measure.map_apply measurable_neg measurableSet_Icc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

 
theorem gaussianReal_Icc_normalQuantile {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianReal 0 1 (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))) =
      ENNReal.ofReal (1 - α) ∧ 0 < normalQuantile (1 - α / 2) := by
  have hzF : stdCDF (normalQuantile (1 - α / 2)) = 1 - α / 2 :=
    stdCDF_normalQuantile (by linarith [hα.2]) (by linarith [hα.1])
  have hz0 : 0 < normalQuantile (1 - α / 2) := by
    rw [← strictMono_stdCDF.lt_iff_lt, stdCDF_zero, hzF]
    linarith [hα.2]
  refine ⟨?_, hz0⟩
  have h1 := gaussianReal_real_Icc_centered 0 one_ne_zero hz0.le
  rw [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, div_one, hzF] at h1
  rw [← ofReal_measureReal (measure_ne_top _ _), h1]
  congr 1
  ring

 
theorem gaussianReal_Icc_normalQuantile_lt {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) :
    gaussianReal β 1 (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))) <
      ENNReal.ofReal (1 - α) := by
  obtain ⟨-, hz0⟩ := gaussianReal_Icc_normalQuantile hα
  have hzF : stdCDF (normalQuantile (1 - α / 2)) = 1 - α / 2 :=
    stdCDF_normalQuantile (by linarith [hα.2]) (by linarith [hα.1])
  have h1 := gaussianReal_real_Icc_lt (m := β) (c := 0) one_ne_zero hz0 hβ.symm
  rw [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, div_one, hzF] at h1
  rw [← ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_lt_ofReal_iff (by linarith [hα.2])]
  linarith

 
theorem ConvergesInProbability.tendsto_localTilt {X : ∀ n, (Fin n → E) → ℝ} {c : ℝ}
    (hc : ConvergesInProbability P X c) (hX : ∀ n, Measurable (X n)) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P]) (h : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P f) n h)
      {x | η ≤ |X n x - c|}) atTop (𝓝 0) := by
  refine (isBoundedScore_score hf hB hσ).tendsto_measure_localTilt_zero (h := fun _ => h)
    (M := |h|) (fun _ => le_rfl) ?_
  have h2 := (vanishesInProbability_iff (P := P) (X := fun n x => ENNReal.ofReal |X n x - c|)
    fun n => (continuous_abs.measurable.comp ((hX n).sub_const _)).ennreal_ofReal).mp hc
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  refine h2.congr fun n => ?_
  congr 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]



theorem integral_localTilt_eq_of_criterion (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ B) (hσ : 0 < Var[f; P])
    (hmean : ∫ y, φ y ∂P = ∫ y, f y ∂P) (hcov : cov[φ, f; P] = Var[f; P]) {n : ℕ} {c : ℝ}
    (hn : c ^ 2 * (2 * B / √Var[f; P]) ^ 2 ≤ n) :
    ∫ y, φ y ∂(localTilt P (score P f) n c) = ∫ y, f y ∂(localTilt P (score P f) n c) := by
  have h1 := integral_localTilt_sub hf hB hφ hC hσ hn
  rw [hmean, hcov, sub_self, sub_self, zero_div, mul_zero, add_zero] at h1
  linarith

end Score

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ : Measure E}
  [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a)
  (hK : IsCellKernel Q₀ K) {f : E → ℝ} {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]



theorem vanishes_centred_localTilt (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hV : 0 < Var[cellMean K f; P]) (h : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
      δ ≤ wassersteinTwo (((ofCellKernel ha hK).terminalLaw f n x).map fun y =>
        √n / √Var[cellMean K f; P] * (y - ∫ y, f y ∂((ofCellKernel ha hK).opinion n x)))
          (gaussianReal 0 1)}) atTop (𝓝 0) := by
  have hmk : ∀ n, IsMarkovKernel ((ofCellKernel ha hK).terminalLaw f n) :=
    (ofCellKernel ha hK).isMarkovKernel_terminalLaw hf
  have hs : ENNReal.ofReal √Var[cellMean K f; P] ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hV)).ne'
  have hmeas : ∀ n, Measurable fun x : Fin n → E =>
      wassersteinTwo (centredErrorLaw ((ofCellKernel ha hK).terminalLaw f) n x)
        (gaussianReal 0 Var[cellMean K f; P].toNNReal) := fun n =>
    Measurable.comp
      (g := fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
        wassersteinTwo (z.1 : Measure ℝ) (z.2 : Measure ℝ))
      (f := fun x => ((((ofCellKernel ha hK).terminalLaw f n x).map fun y =>
          √n * (y - ∫ z, z ∂((ofCellKernel ha hK).terminalLaw f n x))).toProbabilityMeasure,
        (gaussianReal 0 Var[cellMean K f; P].toNNReal).toProbabilityMeasure))
      measurable_wassersteinTwo
      ((measurable_rescale _ (√n) (measurable_kernel_mean _)).prodMk measurable_const)
  have h1 := (vanishesInProbability_iff hmeas).mp
    (vanishes_centred_ofCellKernel (P := P) ha hK hf hB)
    (ENNReal.ofReal √Var[cellMean K f; P] * δ) (ENNReal.mul_pos hs hδ.ne')
  have h2 := (isBoundedScore_score hf hB hσ).tendsto_measure_localTilt_zero
    (h := fun _ => h) (M := |h|) (fun _ => le_rfl) h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => measure_mono fun x hx => ?_
  rw [mem_ofPred_eq] at hx ⊢
  rw [centredErrorLaw, wassersteinTwo_rescale _ hV,
    (ofCellKernel ha hK).integral_terminalLaw ha hf hB]
  exact mul_le_mul_right hx _

omit [StandardBorelSpace E] [Nonempty E] in


theorem tendsto_measure_opinion_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hV : 0 < Var[cellMean K f; P])
    (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P) (h s t : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
      √n * (∫ y, f y ∂((ofCellKernel ha hK).opinion n x) -
        ∫ y, f y ∂(localTilt P (score P f) n h)) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal (h * ((cov[cellMean K f, f; P] - Var[f; P]) / √Var[f; P]))
        Var[cellMean K f; P].toNNReal (Icc s t))) := by
  set β := h * ((cov[cellMean K f, f; P] - Var[f; P]) / √Var[f; P]) with hβ
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have hV0 : Var[cellMean K f; P].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hV).ne'
  have hna := nullSingletonClass_gaussianReal (μ := 0) hV0
  have hclt : ∀ s t : ℝ, Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
        √n * (empMean (cellMean K f) n x -
          ∫ y, cellMean K f y ∂(localTilt P (score P f) n h)) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal 0 Var[cellMean K f; P].toNNReal (Icc s t))) := fun s t => by
    refine (isBoundedScore_score hf hB hσ).tendsto_measure_empMean hm hmB (h := fun _ => h)
      (M := |h|) (fun _ => le_rfl) measurableSet_Icc ?_
    refine measure_mono_null (t := {s, t}) (fun y hy => ?_)
      ((Set.toFinite _).measure_zero _)
    rcases lt_or_ge t s with hts | hst
    · rw [Icc_eq_empty (not_le.mpr hts), frontier_empty] at hy
      exact absurd hy (notMem_empty _)
    · rwa [frontier_Icc hst] at hy
  have hdet : ∀ (c η : ℝ), 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
        η ≤ |c - β - √n * (∫ y, f y ∂((ofCellKernel ha hK).opinion n x) -
          empMean (cellMean K f) n x) - (c - β)|}) atTop (𝓝 0) := by
    intro c η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_const_mul_sqrt_div ha (2 * a * B)).eventually_lt_const hη] with n hn
    rw [eq_comm, ← nonpos_iff_eq_zero, ← measure_empty
      (μ := Measure.pi fun _ : Fin n => localTilt P (score P f) n h)]
    refine measure_mono fun x hx => ?_
    rw [mem_ofPred_eq, sub_sub_cancel_left, abs_neg] at hx
    exact absurd (hx.trans (abs_sqrt_mul_integral_ofCellKernel_sub_le ha hK hf hB n x))
      (not_le.mpr hn)
  have hlim := tendsto_measure_between hclt (hdet s) (hdet t)
  rw [gaussianReal_Icc_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_local_scale_le (h := fun _ => h) (M := |h|) (fun _ => le_rfl)
    (2 * B / √Var[f; P]), eventually_gt_atTop 0] with n hn hpos
  have hn0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hpos)).ne'
  have h1 := integral_localTilt_sub hf hB hm hmB hσ hn
  rw [hmean, sub_self, zero_add] at h1
  have h2 : √n * (∫ y, cellMean K f y ∂(localTilt P (score P f) n h) -
      ∫ y, f y ∂(localTilt P (score P f) n h)) = β := by
    rw [h1, hβ]
    field_simp
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_Icc]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith



theorem tendsto_coverageProb_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hV : 0 < Var[cellMean K f; P])
    (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P) (h : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb P f ((ofCellKernel ha hK).terminalLaw f) n h α) atTop
      (𝓝 (gaussianReal (h * ((cov[cellMean K f, f; P] - Var[f; P]) / √Var[f; P]) /
        √Var[cellMean K f; P]) 1
          (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) := by
  have hmk : ∀ n, IsMarkovKernel ((ofCellKernel ha hK).terminalLaw f n) :=
    (ofCellKernel ha hK).isMarkovKernel_terminalLaw hf
  have hs : 0 < √Var[cellMean K f; P] := Real.sqrt_pos.mpr hV
  have hna := nullSingletonClass_gaussianReal
    (μ := -(h * ((cov[cellMean K f, f; P] - Var[f; P]) / √Var[f; P]) / √Var[cellMean K f; P]))
    one_ne_zero
  rw [← gaussianReal_neg_Icc]
  refine tendsto_coverage_of_limits
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P f) n h)
    (ν := fun n x => (ofCellKernel ha hK).terminalLaw f n x)
    (c := fun n x => ∫ y, f y ∂((ofCellKernel ha hK).opinion n x))
    (θ := fun n _ => ∫ y, f y ∂(localTilt P (score P f) n h))
    (r := fun n => √n / √Var[cellMean K f; P]) ?_
    (fun δ hδ => vanishes_centred_localTilt ha hK hf hB hσ hV h hδ) (fun s t => ?_) hα
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) hs
  · rw [← gaussianReal_Icc_div _ hV]
    refine (tendsto_measure_opinion_sub ha hK hf hB hσ hV hmean h _ _).congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_Icc]
    set e := ∫ y, f y ∂((ofCellKernel ha hK).opinion n x)
    set θ := ∫ y, f y ∂(localTilt P (score P f) n h)
    have h1 : √n / √Var[cellMean K f; P] * (θ - e) =
        -(√n * (e - θ)) / √Var[cellMean K f; P] := by ring
    rw [h1, le_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

 
theorem tendsto_coverageProb_zero_of_ne (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hV : 0 < Var[cellMean K f; P])
    (hmean : ∫ y, cellMean K f y ∂P ≠ ∫ y, f y ∂P) (h : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb P f ((ofCellKernel ha hK).terminalLaw f) n h α) atTop
      (𝓝 0) := by
  have hmk : ∀ n, IsMarkovKernel ((ofCellKernel ha hK).terminalLaw f n) :=
    (ofCellKernel ha hK).isMarkovKernel_terminalLaw hf
  have hs : 0 < √Var[cellMean K f; P] := Real.sqrt_pos.mpr hV
  have hg := isBoundedScore_score hf hB hσ
  set Δ := ∫ y, f y ∂P - ∫ y, cellMean K f y ∂P with hΔ
  have hΔ0 : 0 < |Δ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hmean))
  have hgrow : Tendsto (fun n : ℕ => √(n : ℝ) / √Var[cellMean K f; P] * (|Δ| / 2)) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      hs).atTop_mul_const (by positivity)
  have hpred : Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
      |Δ| / 4 ≤ |∫ y, f y ∂((ofCellKernel ha hK).opinion n x) - ∫ y, cellMean K f y ∂P|}) atTop
      (𝓝 0) :=
    (converges_integral_ofCellKernel (P := P) ha hK hf hB).tendsto_localTilt
      ((ofCellKernel ha hK).measurable_integral_opinion hf) hf hB hσ h (by positivity)
  have hzero : ∀ s t : ℝ, Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
        √n / √Var[cellMean K f; P] * (∫ y, f y ∂(localTilt P (score P f) n h) -
          ∫ y, f y ∂((ofCellKernel ha hK).opinion n x)) ∈ Icc s t}) atTop
      (𝓝 ((0 : Measure ℝ) (Icc s t))) := by
    intro s t
    rw [FunLike.coe_zero, Pi.zero_apply]
    have h1 := hg.tendsto_integral_localTilt hf hB (h := fun _ => h) (M := |h|) fun _ => le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpred
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hgrow.eventually_gt_atTop (max |s| |t|),
      (tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 h1)).2 (|Δ| / 4) (by positivity)]
      with n hn hn2
    refine measure_mono fun x hx => ?_
    rw [mem_ofPred_eq] at hx ⊢
    by_contra hcon
    rw [not_le] at hcon
    rw [Real.norm_eq_abs] at hn2
    set e := ∫ y, f y ∂((ofCellKernel ha hK).opinion n x)
    set θ := ∫ y, f y ∂(localTilt P (score P f) n h)
    have h2 : |Δ| / 2 ≤ |θ - e| := by
      have h3 : Δ = (θ - e) + (e - ∫ y, cellMean K f y ∂P) - (θ - ∫ y, f y ∂P) := by
        rw [hΔ]
        ring
      have h4 : |Δ| ≤ |θ - e| + |e - ∫ y, cellMean K f y ∂P| + |θ - ∫ y, f y ∂P| := by
        rw [h3]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have h5 : 0 ≤ √(n : ℝ) / √Var[cellMean K f; P] := by positivity
    have h6 : |√n / √Var[cellMean K f; P] * (θ - e)| ≤ max |s| |t| := by
      rw [abs_le]
      have h7 := abs_le.1 (le_max_left |s| |t|)
      have h8 := abs_le.1 (le_max_right |s| |t|)
      exact ⟨by linarith [hx.1, h7.1], by linarith [hx.2, h8.2]⟩
    rw [abs_mul, abs_of_nonneg h5] at h6
    exact absurd (hn.trans_le ((mul_le_mul_of_nonneg_left h2 h5).trans h6)) (lt_irrefl _)
  have : NullSingletonClass (0 : Measure ℝ) := ⟨fun _ => rfl⟩
  have h := tendsto_coverage_of_limits
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P f) n h)
    (ν := fun n x => (ofCellKernel ha hK).terminalLaw f n x)
    (c := fun n x => ∫ y, f y ∂((ofCellKernel ha hK).opinion n x))
    (θ := fun n _ => ∫ y, f y ∂(localTilt P (score P f) n h))
    (r := fun n => √n / √Var[cellMean K f; P])
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) hs)
    (fun δ hδ => vanishes_centred_localTilt ha hK hf hB hσ hV h hδ) hzero hα
  rwa [FunLike.coe_zero, Pi.zero_apply] at h





theorem cell_coverage_tfae (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P])
    (hV : 0 < Var[cellMean K f; P]) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    List.TFAE [
      ∀ h : ℝ, ENNReal.ofReal (1 - α) ≤
        liminf (fun n => coverageProb P f ((ofCellKernel ha hK).terminalLaw f) n h α) atTop,
      LocalCoverage P f ((ofCellKernel ha hK).terminalLaw f) (Ioo 0 1),
      ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P ∧ cov[cellMean K f, f; P] = Var[f; P],
      ∀ h : ℝ, ∀ β ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n => coverageProb P f ((ofCellKernel ha hK).terminalLaw f) n h β) atTop
          (𝓝 (ENNReal.ofReal (1 - β)))] := by
  have hα1 : 0 < ENNReal.ofReal (1 - α) := ENNReal.ofReal_pos.mpr (by linarith [hα.2])
  tfae_have 3 → 4 := by
    rintro ⟨h1, h2⟩ h β hβ
    have h3 := tendsto_coverageProb_ofCellKernel (P := P) ha hK hf hB hσ hV h1 h hβ
    rwa [h2, sub_self, zero_div, mul_zero, zero_div,
      (gaussianReal_Icc_normalQuantile hβ).1] at h3
  tfae_have 4 → 2 := fun h1 h β hβ => (h1 h β hβ).liminf_eq.ge
  tfae_have 2 → 1 := fun h1 h => h1 h α hα
  tfae_have 1 → 3 := by
    intro h1
    have hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P := by
      by_contra hne
      have h2 := (tendsto_coverageProb_zero_of_ne (P := P) ha hK hf hB hσ hV hne 0 hα).liminf_eq
      have h3 := h1 0
      rw [h2] at h3
      exact absurd h3 (not_le.mpr hα1)
    refine ⟨hmean, ?_⟩
    by_contra hne
    have h2 := (tendsto_coverageProb_ofCellKernel (P := P) ha hK hf hB hσ hV hmean 1 hα).liminf_eq
    have h3 := h1 1
    rw [h2] at h3
    refine absurd h3 (not_le.mpr (gaussianReal_Icc_normalQuantile_lt hα ?_))
    rw [one_mul]
    exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) (Real.sqrt_pos.mpr hσ).ne')
      (Real.sqrt_pos.mpr hV).ne'
  tfae_finish

end HarmonicRule

section Identities

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f φ : E → ℝ}
  {B C : ℝ}

 
theorem variance_sub_eq_integral_sq (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hmean : ∫ y, φ y ∂P = ∫ y, f y ∂P) :
    Var[fun y => φ y - f y; P] = ∫ y, (φ y - f y) ^ 2 ∂P := by
  have h1 : ∫ y, (φ y - f y) ∂P = 0 := by
    rw [integral_sub (integrable_of_abs_le hφ hC) (integrable_of_abs_le hf hB), hmean, sub_self]
  have h2 : Measurable fun y => φ y - f y := hφ.sub hf
  rw [variance_eq_integral h2.aemeasurable, h1]
  simp only [sub_zero]

 
theorem variance_eq_add_integral_sq (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hmean : ∫ y, φ y ∂P = ∫ y, f y ∂P) (hcov : cov[φ, f; P] = Var[f; P]) :
    Var[φ; P] = Var[f; P] + ∫ y, (φ y - f y) ^ 2 ∂P := by
  have h1 := memLp_two_of_abs_le (q := P) hf hB
  have h2 := memLp_two_of_abs_le (q := P) hφ hC
  rw [← variance_sub_eq_integral_sq hf hB hφ hC hmean]
  have h3 : Var[fun y => φ y - f y; P] = Var[φ; P] - 2 * cov[φ, f; P] + Var[f; P] :=
    variance_sub h2 h1
  rw [h3, hcov]
  ring

 
theorem ConvergesInProbability.unique {X : ∀ n, (Fin n → E) → ℝ} {c d : ℝ}
    (h1 : ConvergesInProbability P X c) (h2 : ConvergesInProbability P X d) : c = d := by
  have h3 := tendstoInMeasure_ae_unique (convergesInProbability_iff.1 h1)
    (convergesInProbability_iff.1 h2)
  obtain ⟨ω, hω⟩ := h3.exists
  exact hω

 
theorem ConvergesInProbability.le_of_vanishes {X : ∀ n, (Fin n → E) → ℝ} {b c : ℝ}
    (hX : ConvergesInProbability P X c)
    (h : VanishesInProbability P fun n x => ENNReal.ofReal (X n x - b)) : c ≤ b := by
  have h1 := hX.comp₂ hX (φ := fun p => max (p.1 - b) 0) (by fun_prop)
  have h2 : ConvergesInProbability P (fun n x => max (X n x - b) 0) 0 := by
    refine h.mono (Eventually.of_forall fun n x => ?_)
    rw [sub_zero, abs_of_nonneg (le_max_right _ _)]
    beta_reduce
    rcases le_total (X n x - b) 0 with h3 | h3
    · rw [max_eq_right h3, ENNReal.ofReal_zero]
      exact zero_le
    · rw [max_eq_left h3]
  have h3 : max (c - b) 0 = 0 := h1.unique h2
  linarith [le_max_left (c - b) 0]

end Identities

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E}
  [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a)
  (hK : IsCellKernel Q₀ K) {f : E → ℝ} {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]

 
theorem converges_excess_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean K f, f; P] = Var[f; P]) :
    ConvergesInProbability P (fun n x => Var[f; (ofCellKernel ha hK).opinion n x] - Var[f; P])
      (∫ y, (cellMean K f y - f y) ^ 2 ∂P + ∫ y, cellVariance K f y ∂P) := by
  have h1 := converges_variance_ofCellKernel (P := P) ha hK hf hB
  refine (h1.comp₂ h1 (φ := fun p => p.1 - Var[f; P]) (by fun_prop)).congr (fun n x => rfl) ?_
  simp only
  rw [variance_eq_add_integral_sq hf hB (measurable_cellMean hf) (abs_cellMean_le hB) hmean hcov]
  ring



theorem ceiling_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean K f, f; P] = Var[f; P])
    (hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; (ofCellKernel ha hK).opinion n x] - Var[f; P])) :
    ∫ y, (cellMean K f y - f y) ^ 2 ∂P = 0 ∧ ∫ y, cellVariance K f y ∂P = 0 := by
  have h0 : 0 ≤ ∫ y, (cellMean K f y - f y) ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
  have h1 : 0 ≤ ∫ y, cellVariance K f y ∂P :=
    integral_nonneg fun y => cellVariance_nonneg K f y
  have h2 := (converges_variance_ofCellKernel (P := P) ha hK hf hB).le_of_vanishes hceil
  rw [variance_eq_add_integral_sq hf hB (measurable_cellMean hf) (abs_cellMean_le hB) hmean
    hcov] at h2
  exact ⟨by linarith, by linarith⟩

end HarmonicRule

end CovarianceLoss.GaussianInterval
