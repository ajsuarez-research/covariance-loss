import CovarianceLoss.ContinuationLimit.RefreshSums
import CovarianceLoss.ContinuationLimit.WithinCellLimit


















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] {J : Type v} {cell : E → J}

section Split

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

 
noncomputable def cellAverage (cell : E → J) (P : Measure E) (Φ : E → F) (y : E) : F :=
  ∫ z, Φ z ∂P[|cell ⁻¹' {cell y}]

 
noncomputable def cellDeviation (cell : E → J) (P : Measure E) (Φ : E → F) (y : E) : F :=
  Φ y - cellAverage cell P Φ y

variable {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {Φ : E → F}
  {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B)

include hP hB in
theorem norm_cellAverage_le (y : E) : ‖cellAverage cell P Φ y‖ ≤ B := by
  have := cond_isProbabilityMeasure (hP (cell y))
  have h := norm_integral_le_of_norm_le_const (μ := P[|cell ⁻¹' {cell y}]) (ae_of_all _ hB)
  rwa [probReal_univ, mul_one] at h

include hP hB in
theorem norm_cellDeviation_le (y : E) : ‖cellDeviation cell P Φ y‖ ≤ 2 * B := by
  refine (norm_sub_le _ _).trans ?_
  linarith [hB y, norm_cellAverage_le hP hB y]

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell)
  (hΦ : StronglyMeasurable Φ)
include hcell

omit [IsProbabilityMeasure P] in
theorem stronglyMeasurable_cellAverage (P : Measure E) (Φ : E → F) :
    StronglyMeasurable (cellAverage cell P Φ) :=
  (StronglyMeasurable.of_discrete
    (f := fun j => ∫ z, Φ z ∂P[|cell ⁻¹' {j}])).comp_measurable hcell

omit [IsProbabilityMeasure P] in
include hΦ in
theorem stronglyMeasurable_cellDeviation (P : Measure E) :
    StronglyMeasurable (cellDeviation cell P Φ) :=
  hΦ.sub (stronglyMeasurable_cellAverage hcell P Φ)

omit [Fintype J] [IsProbabilityMeasure P] in
 
theorem integral_cond_cellAverage [CompleteSpace F] (μ : Measure E) [IsFiniteMeasure μ] {j : J}
    (hj : μ (cell ⁻¹' {j}) ≠ 0) :
    ∫ z, cellAverage cell P Φ z ∂μ[|cell ⁻¹' {j}] = ∫ z, Φ z ∂P[|cell ⁻¹' {j}] := by
  have := cond_isProbabilityMeasure hj
  have h1 : cellAverage cell P Φ =ᵐ[μ[|cell ⁻¹' {j}]] fun _ => ∫ z, Φ z ∂P[|cell ⁻¹' {j}] := by
    filter_upwards [ae_cond_mem (hcell (measurableSet_singleton j))] with z hz
    have h2 : cell z = j := hz
    rw [cellAverage, h2]
  rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]

include hP hB hΦ in
 
theorem integral_cond_cellDeviation [CompleteSpace F] (μ : Measure E) [IsFiniteMeasure μ] {j : J}
    (hj : μ (cell ⁻¹' {j}) ≠ 0) : ∫ z, cellDeviation cell P Φ z ∂μ[|cell ⁻¹' {j}] =
      ∫ z, Φ z ∂μ[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P[|cell ⁻¹' {j}] := by
  have := cond_isProbabilityMeasure hj
  have h1 : Integrable Φ μ[|cell ⁻¹' {j}] :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h2 : Integrable (cellAverage cell P Φ) μ[|cell ⁻¹' {j}] :=
    Integrable.of_bound (stronglyMeasurable_cellAverage hcell P Φ).aestronglyMeasurable B
      (ae_of_all _ (norm_cellAverage_le hP hB))
  rw [← integral_cond_cellAverage hcell (P := P) μ hj, ← integral_sub h1 h2]
  rfl

omit [IsProbabilityMeasure P] in
 
theorem integral_eq_sum_smul_cond (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : ∀ j, μ (cell ⁻¹' {j}) ≠ 0) {g : E → F} (hg : Integrable g μ) :
    ∫ z, g z ∂μ = ∑ j, μ.real (cell ⁻¹' {j}) • ∫ z, g z ∂μ[|cell ⁻¹' {j}] := by
  have h1 (j : J) : μ.real (cell ⁻¹' {j}) • ∫ z, g z ∂μ[|cell ⁻¹' {j}] =
      ∫ z in cell ⁻¹' {j}, g z ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_smul, ENNReal.toReal_inv, Measure.real,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hμ j, measure_ne_top _ _⟩), one_smul]
  simp only [h1]
  rw [← integral_iUnion_fintype (fun j => hcell (measurableSet_singleton j)) (fun i j hij => ?_)
    fun j => hg.integrableOn]
  · rw [← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, setIntegral_univ]
  · exact Disjoint.preimage _ (Set.disjoint_singleton.2 hij)

include hP hB hΦ in
 
theorem integral_cellDeviation_eq_sum [CompleteSpace F] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : ∀ j, μ (cell ⁻¹' {j}) ≠ 0) : ∫ z, cellDeviation cell P Φ z ∂μ =
      ∑ j, μ.real (cell ⁻¹' {j}) •
        (∫ z, Φ z ∂μ[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P[|cell ⁻¹' {j}]) := by
  rw [integral_eq_sum_smul_cond hcell μ hμ (Integrable.of_bound
    (stronglyMeasurable_cellDeviation hcell hΦ P).aestronglyMeasurable (2 * B)
    (ae_of_all _ (norm_cellDeviation_le hP hB)))]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_cond_cellDeviation hP hB hcell hΦ μ (hμ j)]

include hP hB hΦ in
theorem integral_cellDeviation [CompleteSpace F] : ∫ z, cellDeviation cell P Φ z ∂P = 0 := by
  rw [integral_cellDeviation_eq_sum hP hB hcell hΦ P hP]
  exact Finset.sum_eq_zero fun j _ => by rw [sub_self, smul_zero]

include hP hB hΦ in
theorem integral_cellAverage_add (μ : Measure E) [IsProbabilityMeasure μ] :
    ∫ z, Φ z ∂μ = ∫ z, cellAverage cell P Φ z ∂μ + ∫ z, cellDeviation cell P Φ z ∂μ := by
  have h1 : Integrable (cellAverage cell P Φ) μ :=
    Integrable.of_bound (stronglyMeasurable_cellAverage hcell P Φ).aestronglyMeasurable B
      (ae_of_all _ (norm_cellAverage_le hP hB))
  have h2 : Integrable (cellDeviation cell P Φ) μ :=
    Integrable.of_bound (stronglyMeasurable_cellDeviation hcell hΦ P).aestronglyMeasurable (2 * B)
      (ae_of_all _ (norm_cellDeviation_le hP hB))
  rw [← integral_add h1 h2]
  exact integral_congr_ae (ae_of_all _ fun z => (add_sub_cancel _ _).symm)

include hP hB hΦ in
theorem integral_cellAverage [CompleteSpace F] :
    ∫ z, cellAverage cell P Φ z ∂P = ∫ z, Φ z ∂P := by
  rw [integral_cellAverage_add hP hB hcell hΦ P, integral_cellDeviation hP hB hcell hΦ, add_zero]

end Split

section Update

variable {a c : ℝ} {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {B : ℝ}

omit [CompleteSpace H] in
 
theorem integral_feature_snoc (R : HarmonicRule E a) (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (x : Fin n → E) (y : E) :
    ∫ z, Φ z ∂R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (1 - (a + n + 1)⁻¹) • ∫ z, Φ z ∂R.opinion n x +
        (a + n + 1)⁻¹ • ∫ z, Φ z ∂R.smoothing n (x, y) := by
  have h0 : 0 < a + n + 1 := by positivity
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [R.update, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal (inv_nonneg.2 h0.le)]

 
theorem SmoothsWithinCells.integral_feature_smoothing (h : SmoothsWithinCells R cell c)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ)
    (x : Fin n → E) (y : E) : ∫ z, Φ z ∂R.smoothing n (x, y) =
      c • Φ y + (1 - c) • ∫ z, Φ z ∂(R.opinion n x)[|cell ⁻¹' {cell y}] := by
  have := cond_isProbabilityMeasure (h.cell_pos n x (cell y))
  have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [h.smoothing_eq, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hΦ, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal (sub_nonneg.2 hc1)]

 
noncomputable def cellError (R : HarmonicRule E a) (cell : E → J) (P : Measure E) (Φ : E → H)
    (n : ℕ) (x : Fin n → E) (j : J) : H :=
  ∫ z, Φ z ∂(R.opinion n x)[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P[|cell ⁻¹' {j}]

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 < c) (hc1 : c ≤ 1)
  (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

omit [Fintype J] [CompleteSpace H] in
include hcell hΦ in
theorem stronglyMeasurable_cellError (R : HarmonicRule E a) (P : Measure E) (n : ℕ) (j : J) :
    StronglyMeasurable fun x : Fin n → E => cellError R cell P Φ n x j := by
  have hA : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  have h1 (x : Fin n → E) : cellError R cell P Φ n x j =
      ((R.opinion n x).real (cell ⁻¹' {j}))⁻¹ • ∫ z, (cell ⁻¹' {j}).indicator Φ z ∂R.opinion n x -
        ∫ z, Φ z ∂P[|cell ⁻¹' {j}] := by
    rw [cellError, ProbabilityTheory.cond, integral_smul_measure, integral_indicator hA,
      ENNReal.toReal_inv]
    rfl
  simp only [h1]
  refine (StronglyMeasurable.smul ?_ ?_).sub stronglyMeasurable_const
  · exact ((Kernel.measurable_coe _ hA).ennreal_toReal.inv).stronglyMeasurable
  · exact (hΦ.indicator hA).integral_kernel

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [CompleteSpace H] in
include h hP hB in
theorem norm_cellError_le (n : ℕ) (x : Fin n → E) (j : J) :
    ‖cellError R cell P Φ n x j‖ ≤ 2 * B := by
  have hm (μ : Measure E) [IsProbabilityMeasure μ] (hj : μ (cell ⁻¹' {j}) ≠ 0) :
      ‖∫ z, Φ z ∂μ[|cell ⁻¹' {j}]‖ ≤ B := by
    have := cond_isProbabilityMeasure hj
    have h1 := norm_integral_le_of_norm_le_const (μ := μ[|cell ⁻¹' {j}]) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h1
  refine (norm_sub_le _ _).trans ?_
  linarith [hm _ (h.cell_pos n x j), hm P (hP j)]

include h hcell hc0 hc1 ha hP hΦ hB



theorem SmoothsWithinCells.integral_cellDeviation_snoc (n : ℕ) (x : Fin n → E) (y : E) :
    ∫ z, cellDeviation cell P Φ z ∂R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (1 - c / (a + n + 1)) • ∫ z, cellDeviation cell P Φ z ∂R.opinion n x +
        (c / (a + n + 1)) • (cellDeviation cell P Φ y + ((1 - c) / c) •
          (cellError R cell P Φ n x (cell y) - ∫ z, cellDeviation cell P Φ z ∂R.opinion n x)) := by
  have hm := stronglyMeasurable_cellDeviation hcell hΦ P
  have hb := norm_cellDeviation_le (cell := cell) hP hB
  have h1 : a + n + 1 ≠ 0 := by positivity
  rw [integral_feature_snoc R ha hm hb, h.integral_feature_smoothing hc0.le hc1 hm hb,
    integral_cond_cellDeviation hP hB hcell hΦ _ (h.cell_pos n x _)]
  change _ + (a + n + 1)⁻¹ • (_ + (1 - c) • cellError R cell P Φ n x (cell y)) = _
  have h2 := hc0.ne'
  match_scalars <;> field_simp
  ring

omit hΦ in


theorem SmoothsWithinCells.integral_cellAverage_snoc (n : ℕ) (x : Fin n → E) (y : E) :
    ∫ z, cellAverage cell P Φ z ∂R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (1 - (a + n + 1)⁻¹) • ∫ z, cellAverage cell P Φ z ∂R.opinion n x +
        (a + n + 1)⁻¹ • cellAverage cell P Φ y := by
  have hm := stronglyMeasurable_cellAverage hcell P Φ
  have hb := norm_cellAverage_le (cell := cell) hP hB
  rw [integral_feature_snoc R ha hm hb, h.integral_feature_smoothing hc0.le hc1 hm hb,
    integral_cond_cellAverage hcell _ (h.cell_pos n x _)]
  change _ + (a + n + 1)⁻¹ • (_ + (1 - c) • cellAverage cell P Φ y) = _
  module

omit hΦ in
 
theorem SmoothsWithinCells.smul_integral_cellAverage (ω : ℕ → E) (n : ℕ) :
    (a + n) • (∫ z, cellAverage cell P Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P) =
      a • (∫ z, cellAverage cell P Φ z ∂R.opinion 0 (samplePrefix 0 ω) - ∫ z, Φ z ∂P) +
        ∑ i ∈ Finset.range n, (cellAverage cell P Φ (ω i) - ∫ z, Φ z ∂P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a + n + 1 ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, samplePrefix_succ,
      h.integral_cellAverage_snoc hcell hc0 hc1 ha hP hB]
    push_cast
    match_scalars <;> field_simp <;> ring



theorem SmoothsWithinCells.integral_cellDeviation_eq (ω : ℕ → E) (n : ℕ) :
    ∫ z, cellDeviation cell P Φ z ∂R.opinion n (samplePrefix n ω) =
      decay a c n • (∫ z, cellDeviation cell P Φ z ∂R.opinion 0 (samplePrefix 0 ω) +
        ∑ i ∈ Finset.range n, refreshWeight a c i • (cellDeviation cell P Φ (ω i) +
          ((1 - c) / c) • (cellError R cell P Φ i (samplePrefix i ω) (cell (ω i)) -
            ∫ z, cellDeviation cell P Φ z ∂R.opinion i (samplePrefix i ω)))) := by
  refine eq_decay_smul_of_recursion ha hc1
    (y := fun n => ∫ z, cellDeviation cell P Φ z ∂R.opinion n (samplePrefix n ω))
    (z := fun i => cellDeviation cell P Φ (ω i) +
      ((1 - c) / c) • (cellError R cell P Φ i (samplePrefix i ω) (cell (ω i)) -
        ∫ z, cellDeviation cell P Φ z ∂R.opinion i (samplePrefix i ω))) (fun n => ?_) n
  rw [samplePrefix_succ, h.integral_cellDeviation_snoc hcell hc0 hc1 ha hP hΦ hB]

end Update

end CovarianceLoss.ContinuationLimit
