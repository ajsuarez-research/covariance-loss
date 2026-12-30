import CovarianceLoss.ContinuationLimit.WithinCellConsistency











namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u v

variable {E : Type u} [MeasurableSpace E] {J : Type v} {cell : E → J} {a c : ℝ}

 
noncomputable def cellDensity (cell : E → J) (q : Measure E) (γ c : ℝ) (y z : E) : ℝ :=
  1 - γ + (cell ⁻¹' {cell y}).indicator (fun _ => γ * (1 - c) / q.real (cell ⁻¹' {cell y})) z

theorem cellDensity_comm (cell : E → J) (q : Measure E) (γ c : ℝ) (y z : E) :
    cellDensity cell q γ c y z = cellDensity cell q γ c z y := by
  unfold cellDensity
  by_cases hyz : cell z = cell y
  · have h1 : z ∈ cell ⁻¹' {cell y} := hyz
    have h2 : y ∈ cell ⁻¹' {cell z} := hyz.symm
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hyz]
  · have h1 : z ∉ cell ⁻¹' {cell y} := hyz
    have h2 : y ∉ cell ⁻¹' {cell z} := fun h => hyz h.symm
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

theorem cellDensity_nonneg (cell : E → J) (q : Measure E) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hc1 : c ≤ 1) (y z : E) : 0 ≤ cellDensity cell q γ c y z :=
  add_nonneg (sub_nonneg.2 h1) (Set.indicator_nonneg (fun _ _ => div_nonneg
    (mul_nonneg h0 (sub_nonneg.2 hc1)) measureReal_nonneg) _)

 
theorem one_lt_cellDensity_iff {q : Measure E} {γ : ℝ} (h0 : 0 < γ) {y z : E}
    (hyz : cell z = cell y) (hq : 0 < q.real (cell ⁻¹' {cell y})) :
    1 < cellDensity cell q γ c y z ↔ q.real (cell ⁻¹' {cell y}) < 1 - c := by
  have h1 : z ∈ cell ⁻¹' {cell y} := hyz
  rw [cellDensity, Set.indicator_of_mem h1, ← sub_lt_iff_lt_add', sub_sub_cancel, lt_div_iff₀ hq,
    mul_lt_mul_iff_right₀ h0]

variable [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell)
include hcell

theorem measurable_cellDensity (q : Measure E) (γ c : ℝ) (y : E) :
    Measurable (cellDensity cell q γ c y) :=
  measurable_const.add (measurable_const.indicator (hcell (measurableSet_singleton _)))

 
theorem integral_cellDensity (q : Measure E) [IsProbabilityMeasure q] (γ c : ℝ) {y : E}
    (hq : q (cell ⁻¹' {cell y}) ≠ 0) : ∫ z, cellDensity cell q γ c y z ∂q = 1 - γ * c := by
  have hA : MeasurableSet (cell ⁻¹' {cell y}) := hcell (measurableSet_singleton _)
  have h1 := (measureReal_cell_pos hq).ne'
  unfold cellDensity
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_const,
    probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul]
  field_simp
  ring

namespace SmoothsWithinCells

variable {R : HarmonicRule E a} (h : SmoothsWithinCells R cell c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
  (ha : 0 < a)
include h hc0 hc1 ha

 
theorem le_measureReal_opinion (n : ℕ) (x : Fin n → E) (j : J) :
    a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {j}) ≤
      (a + n) * (R.opinion n x).real (cell ⁻¹' {j}) := by
  induction n with
  | zero => rw [Subsingleton.elim x Fin.elim0, Nat.cast_zero, add_zero]
  | succ n ih =>
    have h1 := h.measureReal_opinion_snoc hcell hc0 hc1 ha n (Fin.init x) (x (Fin.last n)) j
    rw [Fin.snoc_init_self] at h1
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h1]
    exact (ih _).trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _))

 
theorem cellDensity_le (n : ℕ) (x : Fin n → E) (y z : E) :
    cellDensity cell (R.opinion n x) (a + n + 1)⁻¹ c y z ≤
      1 + (a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {cell y}))⁻¹ := by
  have h1 : 0 < a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {cell y}) :=
    mul_pos ha (measureReal_cell_pos (h.cell_pos 0 _ _))
  have h2 := measureReal_cell_pos (h.cell_pos n x (cell y))
  have h3 : 0 < a + n := by positivity
  refine add_le_add (sub_le_self _ (by positivity)) ((Set.indicator_le_self' (fun _ _ =>
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hc1)) h2.le) _).trans ?_)
  rw [inv_mul_eq_div, div_div]
  calc (1 - c) / ((a + n + 1) * (R.opinion n x).real (cell ⁻¹' {cell y}))
      ≤ 1 / ((a + n) * (R.opinion n x).real (cell ⁻¹' {cell y})) :=
        div_le_div₀ zero_le_one (sub_le_self _ hc0) (mul_pos h3 h2)
          (mul_le_mul_of_nonneg_right (by linarith) h2.le)
    _ ≤ _ := by
        rw [one_div]
        exact inv_anti₀ h1 (h.le_measureReal_opinion hcell hc0 hc1 ha n x (cell y))

omit ha hc0 in
 
theorem opinion_snoc_eq_withDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (R.opinion n x).withDensity (fun z =>
        ENNReal.ofReal (cellDensity cell (R.opinion n x) (a + n + 1)⁻¹ c y z)) +
      ENNReal.ofReal ((a + n + 1)⁻¹ * c) • Measure.dirac y := by
  have hA : MeasurableSet (cell ⁻¹' {cell y}) := hcell (measurableSet_singleton _)
  have h2 := measureReal_cell_pos (h.cell_pos n x (cell y))
  have hγ : 0 ≤ (a + n + 1)⁻¹ := by positivity
  have hγ1 : (a + n + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : (fun z => ENNReal.ofReal (cellDensity cell (R.opinion n x) (a + n + 1)⁻¹ c y z)) =
      (fun _ => ENNReal.ofReal (1 - (a + n + 1)⁻¹)) + (cell ⁻¹' {cell y}).indicator fun _ =>
        ENNReal.ofReal ((a + n + 1)⁻¹ * (1 - c)) * ((R.opinion n x) (cell ⁻¹' {cell y}))⁻¹ := by
    funext z
    rw [Pi.add_apply, cellDensity, ENNReal.ofReal_add (sub_nonneg.2 hγ1)
      (Set.indicator_nonneg (fun _ _ => div_nonneg (mul_nonneg hγ (sub_nonneg.2 hc1)) h2.le) _)]
    congr 1
    by_cases hz : z ∈ cell ⁻¹' {cell y}
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ENNReal.ofReal_div_of_pos h2,
        ofReal_measureReal, ENNReal.div_eq_inv_mul, mul_comm]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  rw [R.update, h.smoothing_eq, h3, withDensity_add_left measurable_const, withDensity_const,
    withDensity_indicator hA, withDensity_const, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_mul hγ, ProbabilityTheory.cond, smul_smul]
  abel

end SmoothsWithinCells

end CovarianceLoss.ContinuationLimit
