import CovarianceLoss.GaussianInterval.FourPointCoverage
import CovarianceLoss.GaussianInterval.PartitionRoute










namespace CovarianceLoss.GaussianInterval.FourPoint

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet
open scoped ENNReal NNReal Topology

variable {t : ℝ} [ht : Fact (1 < t)] {a : ℝ} (ha : 0 < a)

theorem rule_eq_partitionRule : rule t ha = HarmonicRule.partitionRule (base t) isPos ha :=
  rfl

include ha in
theorem cellParameter_base {n : ℕ} (x : Fin n → FourPoint t) :
    HarmonicRule.cellParameter (base t) isPos a x true = a / 2 + posCount x ∧
      HarmonicRule.cellParameter (base t) isPos a x false = a / 2 + (n - posCount x : ℕ) := by
  have h1 : (base t).real (isPos ⁻¹' {true}) = 1 / 2 := by
    rw [← HarmonicRule.initialWeight_ofCellKernel ha (isCellKernel (t := t))]
    exact initialWeight_rule ha
  have h2 : HarmonicRule.cellParameter (base t) isPos a x true = a / 2 + posCount x := by
    rw [HarmonicRule.cellParameter, h1, mul_one_div]
    rfl
  refine ⟨h2, ?_⟩
  have h3 := HarmonicRule.sum_cellParameter (base t) isPos ha x
  rw [Fintype.sum_bool, h2] at h3
  rw [Nat.cast_sub (hitCount_eq_posCount x ▸ hitCount_le x)]
  linarith

 
theorem terminalLaw_isPos_gamma (n : ℕ) (x : Fin n → FourPoint t) :
    (rule t ha).terminalLaw ((isPos ⁻¹' {true}).indicator 1) n x =
      ((gammaMeasure (a / 2 + posCount x) 1).prod
        (gammaMeasure (a / 2 + (n - posCount x : ℕ)) 1)).map fun p => p.1 / (p.1 + p.2) := by
  set α : Bool → ℝ := HarmonicRule.cellParameter (base t) isPos a x with hα
  have hα0 (j : Bool) : 0 ≤ α j := HarmonicRule.cellParameter_nonneg _ _ ha.le x j
  have (j : Bool) := isProbabilityMeasure_gammaMeasure0 (hα0 j) one_pos
  obtain ⟨h1, h2⟩ := cellParameter_base ha x
  rw [← hα] at h1 h2
  have hp1 : 0 < α true := by
    rw [h1]
    positivity
  have hp2 : 0 < α false := by
    rw [h2]
    positivity
  have h3 := HarmonicRule.terminalLaw_comp_cell (R := rule t ha) ha.le
    (measurable_of_countable (isPos (t := t))) (fun b : Bool => if b then (1 : ℝ) else 0) n x
  have h4 : (fun y : FourPoint t => if isPos y then (1 : ℝ) else 0) =
      (isPos ⁻¹' {true}).indicator 1 := by
    funext y
    by_cases h : isPos y = true
    · rw [ite_eq_left h, indicator_of_mem (show y ∈ isPos ⁻¹' {true} from h), Pi.one_apply]
    · rw [ite_eq_right h, indicator_of_notMem (show y ∉ isPos ⁻¹' {true} from h)]
  have h5 : (rule t ha).cellLimitLaw isPos n x = gammaNormalizedLaw α :=
    HarmonicRule.cellLimitLaw_partitionKernel ha x
  have h6 : (gammaVectorMeasure α).map (fun y => (y true, y false)) =
      (gammaMeasure (α true) 1).prod (gammaMeasure (α false) 1) := by
    have h7 := (iIndepFun_pi (μ := fun j => gammaMeasure0 (α j) 1) (X := fun _ (x : ℝ) => x)
      fun j => aemeasurable_id).indepFun (show true ≠ false by decide)
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply true).aemeasurable
      (measurable_pi_apply false).aemeasurable] at h7
    have h8 (j : Bool) (hj : 0 < α j) : (Measure.pi fun j => gammaMeasure0 (α j) 1).map
        (fun y : Bool → ℝ => y j) = gammaMeasure (α j) 1 := by
      refine (measurePreserving_eval (fun j => gammaMeasure0 (α j) 1) j).map_eq.trans ?_
      rw [gammaMeasure0, ite_eq_right hj.ne']
    rw [gammaVectorMeasure, h7, h8 true hp1, h8 false hp2]
  rw [h4, h5, gammaNormalizedLaw, Measure.map_map (by fun_prop) measurable_gammaNormalized] at h3
  rw [h3, ← h1, ← h2, ← h6, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, Fintype.sum_bool, gammaNormalized, gammaTotal, ite_true,
    Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero]



theorem tendsto_localTilt_rule (h : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt (law t) (score (law t) value) n h) {x |
      ε ≤ wassersteinTwo (centredErrorLaw ((rule t ha).terminalLaw value) n x)
        (gaussianReal 0 (((t + 1) / 2) ^ 2).toNNReal)}) atTop (𝓝 0) := by
  rw [← variance_cellMean_value]
  exact HarmonicRule.tendsto_localTilt_partitionRule (base t) isPos ha measurable_value abs_value_le
    variances_pos.1 h hε

end CovarianceLoss.GaussianInterval.FourPoint
