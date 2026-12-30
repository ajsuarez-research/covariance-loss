import CovarianceLoss.FixedPartition.UniformCalibration









namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

 
theorem lawQuantile_dirac (b : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (Measure.dirac b) p = b := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [lawQuantile_le_iff _ hp.1 hp.2, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : b ≤ z
  · rw [indicator_of_mem (mem_Iic.2 h), Pi.one_apply, ENNReal.toReal_one]
    exact iff_of_true hp.2.le h
  · rw [indicator_of_notMem (notMem_Iic.2 (not_le.1 h)), ENNReal.toReal_zero]
    exact iff_of_false (not_le.2 hp.1) h

 
theorem equalTailed_dirac (b : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    equalTailed (Measure.dirac b) α = {b} := by
  rw [equalTailed, lawQuantile_dirac b ⟨by linarith [hα.1], by linarith [hα.2]⟩,
    lawQuantile_dirac b ⟨by linarith [hα.2], by linarith [hα.1]⟩, Icc_self]

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ : Measure E}
  [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a)
  (hK : IsCellKernel Q₀ K) {f : E → ℝ} {B b : ℝ}

 
theorem terminalLaw_eq_dirac (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hb : ∀ x, cellMean K f x = b) (n : ℕ) (x : Fin n → E) :
    (ofCellKernel ha hK).terminalLaw f n x = Measure.dirac b := by
  have h1 : cellMean K f = fun _ => b := funext hb
  rw [← terminalLaw_cellMean ha hK hf hB, h1, terminalLaw_apply _ measurable_const]
  have h2 : pathTerminal ((ofCellKernel ha hK).future n) (fun _ : E => b) x = fun _ => b := by
    funext ω
    rw [pathTerminal]
    have h3 (k : ℕ) : pathMean ((ofCellKernel ha hK).future n) (fun _ : E => b) x k ω = b := by
      rw [pathMean, integral_const, probReal_univ, one_smul]
    simp only [h3]
    exact limsup_const b
  rw [h2, Measure.map_const, measure_univ, one_smul]

 
theorem lawCoverage_eq_one_of_const (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hb : ∀ x, cellMean K f x = b) (R : Measure E) [IsProbabilityMeasure R]
    (hmean : ∫ y, cellMean K f y ∂R = ∫ y, f y ∂R) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (∀ x, equalTailed ((ofCellKernel ha hK).terminalLaw f n x) α = {b}) ∧
      lawCoverage ((ofCellKernel ha hK).terminalLaw f) f R n α = 1 := by
  have h1 (x : Fin n → E) : equalTailed ((ofCellKernel ha hK).terminalLaw f n x) α = {b} := by
    rw [terminalLaw_eq_dirac ha hK hf hB hb, equalTailed_dirac b hα]
  refine ⟨h1, ?_⟩
  have h2 : ∫ y, f y ∂R = b := by
    rw [← hmean]
    simp only [hb]
    rw [integral_const, probReal_univ, one_smul]
  have h3 : {x : Fin n → E | ∫ y, f y ∂R ∈
      equalTailed ((ofCellKernel ha hK).terminalLaw f n x) α} = univ :=
    eq_univ_of_forall fun x => by
      rw [mem_ofPred_eq, h1, h2]
      exact mem_singleton b
  rw [lawCoverage, h3, probReal_univ]

end CovarianceLoss.FixedPartition
