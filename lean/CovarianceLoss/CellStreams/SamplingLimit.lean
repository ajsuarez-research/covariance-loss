import CovarianceLoss.CellStreams.CellSum















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.SpectralCollapse
  CovarianceLoss.PersistentCoverage CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Rule

variable {E : Type u} [MeasurableSpace E] {J : Type v} [DecidableEq J] [Fintype J]
  [MeasurableSpace J] [MeasurableSingletonClass J] {cell : E → J} {a c : ℝ} {R : HarmonicRule E a}

 
noncomputable def cellMass (R : HarmonicRule E a) (cell : E → J) (j : J) : ℝ :=
  a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {j})

 
noncomputable def cellStart (R : HarmonicRule E a) (cell : E → J) (j : J) : Measure E :=
  (R.opinion 0 (Fin.elim0 : Fin 0 → E))[|cell ⁻¹' {j}]

variable (h : SmoothsWithinCells R cell c) (hcell : Measurable cell)

omit [DecidableEq J] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
include h in
theorem cellMass_pos (ha : 0 < a) (j : J) : 0 < cellMass R cell j :=
  mul_pos ha (ENNReal.toReal_pos (h.cell_pos 0 _ j) (measure_ne_top _ _))

omit [DecidableEq J] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
include h in
theorem isProbabilityMeasure_cellStart (j : J) : IsProbabilityMeasure (cellStart R cell j) :=
  cond_isProbabilityMeasure (h.cell_pos 0 _ j)

omit [DecidableEq J] in
include hcell in
 
theorem sum_cellMass (R : HarmonicRule E a) : ∑ j, cellMass R cell j = a := by
  have h1 : ∑ j, (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {j}) = 1 := by
    have h2 := sum_measureReal_preimage_singleton (μ := R.opinion 0 (Fin.elim0 : Fin 0 → E))
      (Finset.univ : Finset J) (f := cell) fun j _ => hcell (measurableSet_singleton j)
    rw [h2, Finset.coe_univ, Set.preimage_univ, probReal_univ]
  simp only [cellMass, ← Finset.mul_sum, h1, mul_one]

variable {l : ℕ → J} {y : J → ℕ → E} (hy : ∀ j m, cell (y j m) = j) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
  (ha : 0 < a)

include h hcell hy hc0 hc1 ha

 
theorem measureReal_opinion_realize (n : ℕ) (j : J) :
    (R.opinion n (samplePrefix n (realize l y))).real (cell ⁻¹' {j}) =
      cellWeight (cellMass R cell) l n j := by
  have h1 := cellMass_realize (l := l) hy h hcell hc0 hc1 ha j n
  have h2 : 0 < a + n := by positivity
  rw [cellWeight, sum_cellMass hcell R, eq_div_iff h2.ne', mul_comm]
  exact h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {Φ : E → H} {B : ℝ}
  (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)

include hP hΦ hB

omit [CompleteSpace H] in



theorem scaledError_realize (n : ℕ) :
    √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n (realize l y)) - ∫ z, Φ z ∂P) =
      cellSum (P.map cell) (cellMass R cell) c (fun j => P[|cell ⁻¹' {j}]) (cellStart R cell) Φ n
        (l, y) := by
  have h1 : ∫ z, Φ z ∂R.opinion n (samplePrefix n (realize l y)) =
      ∑ j, cellWeight (cellMass R cell) l n j •
        ∫ z, Φ z ∂localState (cellMass R cell j) c (cellStart R cell j) (y j) (visits l j n) := by
    rw [integral_eq_sum_smul_cond hcell _ (h.cell_pos n _) (integrable_of_norm_le hΦ hB _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [measureReal_opinion_realize h hcell hy hc0 hc1 ha,
      cond_opinion_realize hy h hcell hc0 hc1 ha]
    rfl
  have h2 : ∫ z, Φ z ∂P = ∑ j, (P.map cell).real {j} • ∫ z, Φ z ∂P[|cell ⁻¹' {j}] := by
    rw [integral_eq_sum_smul_cond hcell P hP (integrable_of_norm_le hΦ hB P)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_measureReal_apply hcell (measurableSet_singleton j)]
  rw [h1, h2, cellSum, betweenSum, withinSum, ← Finset.sum_sub_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  module

end Rule

section Realized

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {cell : E → J} (hcell : Measurable cell) {P : Measure E}
  [IsProbabilityMeasure P] [hκ : ∀ j, IsProbabilityMeasure P[|cell ⁻¹' {j}]]

omit [IsProbabilityMeasure P] in
include hcell in
 
theorem ae_mem_cells : ∀ᵐ y ∂(streamLaw fun j => P[|cell ⁻¹' {j}]), ∀ j m, cell (y j m) = j := by
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ?_
  have h1 : ∀ᵐ x ∂P[|cell ⁻¹' {j}], cell x = j := by
    filter_upwards [ae_cond_mem (μ := P) (hcell (measurableSet_singleton j))] with x hx
    exact hx
  rw [← map_stream_apply (fun j => P[|cell ⁻¹' {j}]) j m] at h1
  exact ae_of_ae_map (measurable_stream_apply j m).aemeasurable h1

end Realized

section Covariance

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {cell : E → J} (hcell : Measurable cell) {P : Measure E}
  [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ} (hΦ : StronglyMeasurable Φ)
  (hB : ∀ x, ‖Φ x‖ ≤ B)

include hcell hP hΦ hB

 
theorem featureCovariance_labels :
    featureCovariance (P.map cell) (fun j => ∫ z, Φ z ∂P[|cell ⁻¹' {j}]) =
      betweenCovariance cell P Φ := by
  have h1 := featureCovariance_cellSmoothing hcell hP hΦ hB le_rfl zero_le_one
  have h2 : cellSmoothing cell P 0 Φ = cellAverage cell P Φ := by
    funext y
    rw [cellSmoothing, zero_smul, zero_add, sub_zero, one_smul]
    rfl
  rw [h2, zero_pow two_ne_zero, zero_smul, add_zero] at h1
  rw [← h1, featureCovariance, featureCovariance]
  congr 2
  exact Measure.map_map (measurable_of_countable _) hcell

end Covariance

section Limit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {cell : E → J} {a c : ℝ}
  {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
  (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {Φ : E → H}
  {B : ℝ} (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
include h hcell hc hc1 ha hP hΦ hB




theorem exists_sampling_limit_of_streams :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
        √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P)) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => P) (N : Measure H) := by
  classical
  have hJ : Nonempty J := ⟨cell (Classical.arbitrary E)⟩
  have hκ : ∀ j, IsProbabilityMeasure P[|cell ⁻¹' {j}] := fun j =>
    cond_isProbabilityMeasure (hP j)
  have hS : ∀ j, IsProbabilityMeasure (cellStart R cell j) := isProbabilityMeasure_cellStart h
  have hν : IsProbabilityMeasure (P.map cell) :=
    (Measure.isProbabilityMeasure_map_iff hcell.aemeasurable).2 inferInstance
  have hν1 (j : J) : P.map cell {j} = P (cell ⁻¹' {j}) :=
    Measure.map_apply hcell (measurableSet_singleton j)
  have hν2 (j : J) : 0 < (P.map cell).real {j} := by
    rw [map_measureReal_apply hcell (measurableSet_singleton j)]
    exact measureReal_cell_pos (hP j)
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_cellSum_limit (S₀ := cellStart R cell)
    (κ := fun j => P[|cell ⁻¹' {j}]) (cellMass_pos h ha) hc hc1 hΦ hB hν2
  refine ⟨N, h1, h2, ?_, ?_⟩
  · rw [h3, featureCovariance_labels hcell hP hΦ hB, withinCovariance]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_measureReal_apply hcell (measurableSet_singleton j)]
  have hlaw := map_realize_cells hcell P hν1
  have hT (n : ℕ) : Measurable fun ω : ℕ → E =>
      √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P) :=
    ((((hΦ.integral_kernel (κ := R.opinion n)).comp_measurable (measurable_samplePrefix
      n)).sub stronglyMeasurable_const).const_smul _).measurable
  have hr : Measurable fun q : (ℕ → J) × (J → ℕ → E) => realize q.1 q.2 := measurable_realize
  have hae (n : ℕ) : ∀ᵐ q ∂((Measure.infinitePi fun _ : ℕ => P.map cell).prod
      (streamLaw fun j => P[|cell ⁻¹' {j}])),
      √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n (realize q.1 q.2)) - ∫ z, Φ z ∂P) =
        cellSum (P.map cell) (cellMass R cell) c (fun j => P[|cell ⁻¹' {j}]) (cellStart R cell) Φ n
          q := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_cells (P := P) hcell)] with q hq
    exact scaledError_realize h hcell hq (by linarith) hc1 ha hP hΦ hB n
  refine ⟨fun n => (hT n).aemeasurable, aemeasurable_id, ?_⟩
  convert h4.tendsto using 2 with n
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, ← hlaw,
    Measure.map_map (hT n) hr]
  exact Measure.map_congr (hae n)

end Limit

end CovarianceLoss.CellStreams
