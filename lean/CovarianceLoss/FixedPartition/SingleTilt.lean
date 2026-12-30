import CovarianceLoss.GaussianInterval.FourPoint
import CovarianceLoss.GaussianInterval.PartitionRoute















namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u v

section Criterion

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ : Measure E}
  [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a)
  (hK : IsCellKernel Q₀ K) {f : E → ℝ} {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]

omit [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel K] [IsProbabilityMeasure P] in


theorem tilt_mean_ne_zero (hσ : 0 < Var[f; P]) (hV : 0 < Var[cellMean K f; P]) {h : ℝ} (hh : h ≠ 0)
    (hcov : cov[cellMean K f, f; P] ≠ Var[f; P]) :
    h * ((cov[cellMean K f, f; P] - Var[f; P]) / √Var[f; P]) / √Var[cellMean K f; P] ≠ 0 :=
  div_ne_zero (mul_ne_zero hh (div_ne_zero (sub_ne_zero.mpr hcov) (Real.sqrt_pos.mpr hσ).ne'))
    (Real.sqrt_pos.mpr hV).ne'






theorem single_tilt_tfae (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P])
    (hV : 0 < Var[cellMean K f; P]) {h : ℝ} (hh : h ≠ 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    List.TFAE [
      ENNReal.ofReal (1 - α) ≤ liminf (fun n =>
        coverageProb P f ((HarmonicRule.ofCellKernel ha hK).terminalLaw f) n h α) atTop,
      ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P ∧ cov[cellMean K f, f; P] = Var[f; P],
      LocalCoverage P f ((HarmonicRule.ofCellKernel ha hK).terminalLaw f) (Ioo 0 1),
      ∀ h' : ℝ, ∀ β ∈ Ioo (0 : ℝ) 1, Tendsto (fun n =>
        coverageProb P f ((HarmonicRule.ofCellKernel ha hK).terminalLaw f) n h' β) atTop
          (𝓝 (ENNReal.ofReal (1 - β)))] := by
  have hall := HarmonicRule.cell_coverage_tfae (P := P) ha hK hf hB hσ hV hα
  tfae_have 2 ↔ 3 := hall.out 3 2
  tfae_have 2 ↔ 4 := hall.out 3 4
  tfae_have 3 → 1 := fun h1 => h1 h α hα
  tfae_have 1 → 2 := by
    intro h1
    have hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P := by
      by_contra hne
      rw [(HarmonicRule.tendsto_coverageProb_zero_of_ne (P := P) ha hK hf hB hσ hV hne h
        hα).liminf_eq] at h1
      exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr (by linarith [hα.2])))
    refine ⟨hmean, ?_⟩
    by_contra hne
    rw [(HarmonicRule.tendsto_coverageProb_ofCellKernel (P := P) ha hK hf hB hσ hV hmean h
      hα).liminf_eq] at h1
    exact absurd h1 (not_le.mpr (gaussianReal_Icc_normalQuantile_lt hα
      (tilt_mean_ne_zero hσ hV hh hne)))
  tfae_finish



theorem exists_limit_lt (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P])
    (hV : 0 < Var[cellMean K f; P]) (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean K f, f; P] ≠ Var[f; P]) {h : ℝ} (hh : h ≠ 0) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) : ∃ c < ENNReal.ofReal (1 - α), Tendsto (fun n =>
      coverageProb P f ((HarmonicRule.ofCellKernel ha hK).terminalLaw f) n h α) atTop (𝓝 c) :=
  ⟨_, gaussianReal_Icc_normalQuantile_lt hα (tilt_mean_ne_zero hσ hV hh hcov),
    HarmonicRule.tendsto_coverageProb_ofCellKernel (P := P) ha hK hf hB hσ hV hmean h hα⟩



theorem tendsto_coverageProb_zero_tilt (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hV : 0 < Var[cellMean K f; P])
    (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb P f ((HarmonicRule.ofCellKernel ha hK).terminalLaw f) n 0 α)
      atTop (𝓝 (ENNReal.ofReal (1 - α))) := by
  have h1 := HarmonicRule.tendsto_coverageProb_ofCellKernel (P := P) ha hK hf hB hσ hV hmean 0 hα
  rwa [zero_mul, zero_div, (gaussianReal_Icc_normalQuantile hα).1] at h1

end Criterion

section Partition

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {J : Type v} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] (c : E → J) [PositiveCells Q₀ c] {a : ℝ} (ha : 0 < a) {f : E → ℝ}
  {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]



theorem partition_single_tilt_tfae (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P])
    (hV : 0 < Var[cellMean (partitionKernel Q₀ c) f; P]) {h : ℝ} (hh : h ≠ 0) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    List.TFAE [
      ENNReal.ofReal (1 - α) ≤ liminf (fun n =>
        coverageProb P f ((HarmonicRule.partitionRule Q₀ c ha).terminalLaw f) n h α) atTop,
      ∫ y, cellMean (partitionKernel Q₀ c) f y ∂P = ∫ y, f y ∂P ∧
        cov[cellMean (partitionKernel Q₀ c) f, f; P] = Var[f; P],
      LocalCoverage P f ((HarmonicRule.partitionRule Q₀ c ha).terminalLaw f) (Ioo 0 1),
      ∀ h' : ℝ, ∀ β ∈ Ioo (0 : ℝ) 1, Tendsto (fun n =>
        coverageProb P f ((HarmonicRule.partitionRule Q₀ c ha).terminalLaw f) n h' β) atTop
          (𝓝 (ENNReal.ofReal (1 - β)))] :=
  single_tilt_tfae ha (isCellKernel_partitionKernel Q₀ c) hf hB hσ hV hh hα

end Partition

namespace UniformFourPoint

open CovarianceLoss.GaussianInterval.FourPoint

variable {t : ℝ} [ht : Fact (1 < t)] {a : ℝ} (ha : 0 < a)

 
theorem integral_value : ∫ y, value y ∂(base t) = 0 ∧
    ∫ y, cellMean (kernel t) value y ∂(base t) = 0 := by
  constructor
  · rw [integral_base]
    simp only [value, posNear, posFar, negNear, negFar]
    ring
  · rw [integral_base, cellMean_value, cellMean_value, cellMean_value, cellMean_value,
      isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

 
theorem variance_value : Var[value; base t] = (1 + t ^ 2) / 2 := by
  rw [variance_eq_integral measurable_value.aemeasurable, integral_value.1, integral_base]
  simp only [value, posNear, posFar, negNear, negFar]
  ring

 
theorem variance_cellMean_value :
    Var[cellMean (kernel t) value; base t] = ((t + 1) / 2) ^ 2 := by
  rw [variance_eq_integral (measurable_cellMean measurable_value).aemeasurable, integral_value.2,
    integral_base, cellMean_value, cellMean_value, cellMean_value, cellMean_value, isPos_posNear,
    isPos_posFar, isPos_negNear, isPos_negFar]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

 
theorem covariance_value :
    cov[cellMean (kernel t) value, value; base t] = ((t + 1) / 2) ^ 2 := by
  rw [covariance, integral_value.1, integral_value.2, integral_base, cellMean_value, cellMean_value,
    cellMean_value, cellMean_value, isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar]
  simp only [ite_true, Bool.false_eq_true, ite_false, value, posNear, posFar, negNear, negFar]
  ring

 
theorem variance_sub_covariance :
    Var[value; base t] = cov[cellMean (kernel t) value, value; base t] + (t - 1) ^ 2 / 4 ∧
      cov[cellMean (kernel t) value, value; base t] ≠ Var[value; base t] := by
  have h1 := ht.out
  have h2 : 0 < (t - 1) ^ 2 := by nlinarith
  rw [variance_value, covariance_value]
  refine ⟨by ring, fun h => ?_⟩
  nlinarith

theorem variance_value_pos : 0 < Var[value; base t] := by
  rw [variance_value]
  positivity

theorem variance_cellMean_value_pos : 0 < Var[cellMean (kernel t) value; base t] := by
  have h1 := ht.out
  rw [variance_cellMean_value]
  positivity



theorem tendsto_coverageProb_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb (base t) value ((rule t ha).terminalLaw value) n 0 α) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) :=
  tendsto_coverageProb_zero_tilt ha isCellKernel measurable_value abs_value_le variance_value_pos
    variance_cellMean_value_pos (integral_value.2.trans integral_value.1.symm) hα



theorem exists_limit_lt_of_ne_zero {h : ℝ} (hh : h ≠ 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ c < ENNReal.ofReal (1 - α), Tendsto (fun n =>
      coverageProb (base t) value ((rule t ha).terminalLaw value) n h α) atTop (𝓝 c) :=
  exists_limit_lt ha isCellKernel measurable_value abs_value_le variance_value_pos
    variance_cellMean_value_pos (integral_value.2.trans integral_value.1.symm)
    variance_sub_covariance.2 hh hα



theorem three :
    (∀ x : FourPoint 3, cellMean (kernel 3) value x = if isPos x then 2 else -2) ∧
      ∫ y, cellMean (kernel 3) value y ∂(base 3) = 0 ∧ ∫ y, value y ∂(base 3) = 0 ∧
      Var[cellMean (kernel 3) value; base 3] = 4 ∧
      cov[cellMean (kernel 3) value, value; base 3] = 4 ∧ Var[value; base 3] = 5 := by
  refine ⟨fun x => ?_, integral_value.2, integral_value.1, ?_, ?_, ?_⟩
  · rw [cellMean_value]
    norm_num
  · rw [variance_cellMean_value]
    norm_num
  · rw [covariance_value]
    norm_num
  · rw [variance_value]
    norm_num

end UniformFourPoint

end CovarianceLoss.FixedPartition
