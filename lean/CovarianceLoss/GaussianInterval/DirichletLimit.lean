import CovarianceLoss.GaussianInterval.DirichletMoments
import CovarianceLoss.GaussianInterval.FiniteCoverage













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open CovarianceLoss.Dirichlet (gammaNormalizedLaw)
open scoped ENNReal NNReal Topology

universe u v

theorem abs_indicator_one_le {E : Type*} (A : Set E) (y : E) :
    |A.indicator (1 : E → ℝ) y| ≤ 1 := by
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy, Pi.one_apply, abs_one]
  · rw [indicator_of_notMem hy, abs_zero]
    exact zero_le_one

theorem sum_scaled_weight {E : Type*} [MeasurableSpace E] {J : Type*} [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {c : E → J} (hc : Measurable c)
    (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) : ∑ j, s * μ.real (c ⁻¹' {j}) = s := by
  rw [← Finset.mul_sum, sum_measureReal_preimage_singleton _ fun j _ =>
    hc (measurableSet_singleton j)]
  simp

section Steps

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E] {J : Type v}

 
noncomputable def cellLimit (q : (k : ℕ) → Kernel (History H E k) E) (c : E → J) (h : H)
    (p : ℕ → E) (j : J) : ℝ :=
  pathTerminal q ((c ⁻¹' {j}).indicator 1) h p

variable {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  {r : (k : ℕ) → Kernel (History H E k × E) E} [∀ k, IsMarkovKernel (r k)] {s : ℝ}
  [MeasurableSpace J] [MeasurableSingletonClass J] {c : E → J}

omit [∀ k, IsMarkovKernel (q k)] in
theorem measurable_cellLimit (hc : Measurable c) (h : H) : Measurable (cellLimit q c h) :=
  measurable_pi_iff.2 fun j => measurable_pathTerminal_right _
    (measurable_one.indicator (hc (measurableSet_singleton j))) h

variable [StandardBorelSpace E] [Nonempty E] [Fintype J]

 
theorem map_cellLimit (hq : HarmonicSteps q r s) (hs : 0 < s) (hc : Measurable c)
    (hr : KeepsCells r c) (h : H) :
    (continuation q h).map (cellLimit q c h) =
      gammaNormalizedLaw fun j => s * (q 0 (start h)).real (c ⁻¹' {j}) := by
  have hα (j : J) : 0 ≤ s * (q 0 (start h)).real (c ⁻¹' {j}) :=
    mul_nonneg hs.le measureReal_nonneg
  have hsum : ∑ j, s * (q 0 (start h)).real (c ⁻¹' {j}) = s := sum_scaled_weight hc _ s
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have hm := measurable_cellLimit (q := q) hc h
  refine bounded_pi_measure_ext zero_le_one ?_ (ae_abs_gammaNormalizedLaw_le hα) fun m => ?_
  · refine ae_all_iff.2 fun j => ?_
    have hj : MeasurableSet {w : J → ℝ | |w j| ≤ 1} :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply j)) measurable_const
    have hf : Measurable ((c ⁻¹' {j}).indicator (1 : E → ℝ)) :=
      measurable_one.indicator (hc (measurableSet_singleton j))
    rw [ae_map_iff hm.aemeasurable hj]
    filter_upwards [(hq.harmonicPath hs.le hf (abs_indicator_one_le _) h).terminal_bound
      (hq.ae_tendsto_pathTerminal hs.le hf (abs_indicator_one_le _) h)] with p hp
    exact hp
  · have h4 : Measurable fun w : J → ℝ => ∏ j, w j ^ m j := by fun_prop
    rw [integral_map hm.aemeasurable h4.aestronglyMeasurable,
      integral_prod_pow_gammaNormalizedLaw hα (by rw [hsum]; exact hs), hsum]
    refine (integral_prod_pathTerminal_pow hq hs hc hr h m).trans ?_
    rw [cellScore, Nat.cast_zero, add_zero]

 
theorem pathTerminal_comp_cell (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hc : Measurable c)
    (g : J → ℝ) (h : H) :
    ∀ᵐ p ∂(continuation q h),
      pathTerminal q (fun y => g (c y)) h p = ∑ j, cellLimit q c h p j * g j := by
  have hf (j : J) : Measurable ((c ⁻¹' {j}).indicator (1 : E → ℝ)) :=
    measurable_one.indicator (hc (measurableSet_singleton j))
  filter_upwards [ae_all_iff.2 fun j =>
    hq.ae_tendsto_pathTerminal hs (hf j) (abs_indicator_one_le _) h] with p hp
  have h1 (k : ℕ) : pathMean q (fun y => g (c y)) h k p =
      ∑ j, pathMean q ((c ⁻¹' {j}).indicator 1) h k p * g j := by
    rw [pathMean, integral_comp_cell _ hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pathMean, integral_indicator_one (hc (measurableSet_singleton j))]
  have h2 : Tendsto (fun k => pathMean q (fun y => g (c y)) h k p) atTop
      (𝓝 (∑ j, cellLimit q c h p j * g j)) := by
    simp only [h1]
    exact tendsto_finsetSum _ fun j _ => (hp j).mul_const _
  exact h2.limsup_eq

end Steps

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {J : Type v}

 
def cellCount [DecidableEq J] (c : E → J) {n : ℕ} (x : Fin n → E) (j : J) : ℕ :=
  (Finset.univ.filter fun i => c (x i) = j).card

variable [StandardBorelSpace E] [Nonempty E]

 
noncomputable def cellLimitLaw (R : HarmonicRule E a) (c : E → J) (n : ℕ) (x : Fin n → E) :
    Measure (J → ℝ) :=
  (continuation (R.future n) x).map (cellLimit (R.future n) c x)

variable {R : HarmonicRule E a} {c : E → J} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J]




theorem Keeps.cellLimitLaw_eq [DecidableEq J] (hR : R.Keeps c) (ha : 0 < a) (hc : Measurable c)
    {n : ℕ} (x : Fin n → E) : R.cellLimitLaw c n x =
      gammaNormalizedLaw fun j => a * R.initialWeight (c ⁻¹' {j}) + cellCount c x j := by
  have hn : 0 < a + n := by positivity
  rw [cellLimitLaw, map_cellLimit (R.harmonicSteps n) hn hc (hR.keepsCells n) x]
  congr 1
  funext j
  rw [R.future_zero]
  have (y : E) : Decidable (y ∈ c ⁻¹' {j}) := decEq (c y) j
  rw [hR.scaled_weight ha j x]
  congr 2
  exact congrArg Finset.card (Finset.filter_congr fun i _ => Iff.rfl)



theorem terminalLaw_comp_cell (ha : 0 ≤ a) (hc : Measurable c) (g : J → ℝ) (n : ℕ)
    (x : Fin n → E) : R.terminalLaw (fun y => g (c y)) n x =
      (R.cellLimitLaw c n x).map fun w => ∑ j, w j * g j := by
  have hg : Measurable fun y => g (c y) := (measurable_of_countable g).comp hc
  have hs : Measurable fun w : J → ℝ => ∑ j, w j * g j := by fun_prop
  rw [terminalLaw_apply _ hg, cellLimitLaw, Measure.map_map hs (measurable_cellLimit hc x)]
  exact Measure.map_congr (pathTerminal_comp_cell (R.harmonicSteps n) (by positivity) hc g x)

variable {Q₀ : Measure E} [IsProbabilityMeasure Q₀]



theorem cellLimitLaw_partitionKernel [DecidableEq J] [PositiveCells Q₀ c] (ha : 0 < a) {n : ℕ}
    (x : Fin n → E) :
    (ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)).cellLimitLaw c n x =
      gammaNormalizedLaw fun j => a * Q₀.real (c ⁻¹' {j}) + cellCount c x j := by
  rw [(keeps_ofCellKernel ha _ partitionKernel_ae_cell).cellLimitLaw_eq ha
    (PositiveCells.measurable Q₀) x]
  simp only [initialWeight_ofCellKernel]



theorem terminalLaw_partitionKernel [DecidableEq J] [PositiveCells Q₀ c] (ha : 0 < a) {f : E → ℝ}
    {B : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {n : ℕ} (x : Fin n → E) :
    (ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)).terminalLaw f n x =
      (gammaNormalizedLaw fun j => a * Q₀.real (c ⁻¹' {j}) + cellCount c x j).map
        fun w => ∑ j, w j * ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) := by
  rw [← cellLimitLaw_partitionKernel ha x, ← terminalLaw_comp_cell ha.le
    (PositiveCells.measurable Q₀) fun j => ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]),
    ← terminalLaw_cellMean ha _ hf hB n x]
  rfl

end HarmonicRule

end CovarianceLoss.GaussianInterval
