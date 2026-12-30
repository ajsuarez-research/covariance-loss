import CovarianceLoss.ContinuationLimit.WithinCellDensity
import CovarianceLoss.StationaryPrediction.Criterion
import CovarianceLoss.SymmetricMixture.Relaxation





































namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel
open CovarianceLoss.StationaryPrediction CovarianceLoss.SymmetricMixture
open scoped ENNReal

universe u v

variable {E : Type u} [MeasurableSpace E] {J : Type v} [MeasurableSpace J]
  [MeasurableSingletonClass J] {cell : E → J} {a c : ℝ}

section Weight

variable {q : Measure E} {γ : ℝ} {κ : Kernel E E}

 
theorem measurable_uncurry_cellDensity [Countable J] (hcell : Measurable cell) (q : Measure E)
    (γ c : ℝ) : Measurable (Function.uncurry (cellDensity cell q γ c)) := by
  classical
  have h1 : Function.uncurry (cellDensity cell q γ c) = (fun p : J × J =>
      1 - γ + if p.2 = p.1 then γ * (1 - c) / q.real (cell ⁻¹' {p.1}) else 0) ∘
        fun p : E × E => (cell p.1, cell p.2) := by
    funext p
    simp only [Function.uncurry, cellDensity, Function.comp_apply, Set.indicator_apply,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [h1]
  exact (measurable_of_countable _).comp
    ((hcell.comp measurable_fst).prodMk (hcell.comp measurable_snd))

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem cellDensity_le_sum [Fintype J] (q : Measure E) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (y z : E) :
    cellDensity cell q γ c y z ≤ 1 + ∑ j, (q.real (cell ⁻¹' {j}))⁻¹ := by
  have h1 : γ * (1 - c) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.2 hc1) hγ1).trans (sub_le_self _ hc0)
  refine add_le_add (sub_le_self _ hγ0) ((Set.indicator_le_self' (fun _ _ =>
    div_nonneg (mul_nonneg hγ0 (sub_nonneg.2 hc1)) measureReal_nonneg) _).trans ?_)
  refine (div_le_div_of_nonneg_right h1 measureReal_nonneg).trans ?_
  rw [one_div]
  exact Finset.single_le_sum (f := fun j => (q.real (cell ⁻¹' {j}))⁻¹)
    (fun j _ => inv_nonneg.2 measureReal_nonneg) (Finset.mem_univ (cell y))




theorem isMixture_of_density_atom [IsProbabilityMeasure q] (hcell : Measurable cell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hq : ∀ y, q (cell ⁻¹' {cell y}) ≠ 0)
    (hκ : ∀ y, κ y = q.withDensity (fun z => ENNReal.ofReal (cellDensity cell q γ c y z)) +
      ENNReal.ofReal (γ * c) • Measure.dirac y) :
    IsMixture κ q (cellDensity cell q γ c) Kernel.id := by
  intro y B hB
  have hA : MeasurableSet (cell ⁻¹' {cell y}) := hcell (measurableSet_singleton _)
  have hn := cellDensity_nonneg cell q hγ0 hγ1 hc1 y
  have hi : Integrable (cellDensity cell q γ c y) q := by
    unfold cellDensity
    exact (integrable_const _).add ((integrable_const _).indicator hA)
  have h2 : ∫⁻ z in B, ENNReal.ofReal (cellDensity cell q γ c y z) ∂q =
      ENNReal.ofReal (∫ z in B, cellDensity cell q γ c y z ∂q) :=
    (ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)).symm
  have h3 : ∫ z, (1 - cellDensity cell q γ c y z) ∂q = γ * c := by
    rw [integral_one_sub hi, integral_cellDensity hcell _ _ _ (hq y), sub_sub_cancel]
  rw [mixtureValue_id _ _ y hB, measureReal_def, hκ y, add_apply, withDensity_apply _ hB, h2,
    smul_apply, smul_eq_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun z _ => hn z), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hγ0 hc0), Measure.dirac_apply' _ hB]
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, h3, Pi.one_apply, ENNReal.toReal_one,
      mul_one]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.toReal_zero, mul_zero]



theorem isReversible_of_density_atom [Fintype J] [IsProbabilityMeasure q]
    (hcell : Measurable cell) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hq : ∀ y, q (cell ⁻¹' {cell y}) ≠ 0)
    (hκ : ∀ y, κ y = q.withDensity (fun z => ENNReal.ofReal (cellDensity cell q γ c y z)) +
      ENNReal.ofReal (γ * c) • Measure.dirac y) : κ.IsReversible q :=
  (isMixture_of_density_atom hcell hγ0 hγ1 hc0 hc1 hq hκ).isReversible
    (measurable_uncurry_cellDensity hcell q γ c) (cellDensity_comm cell q γ c)
    (cellDensity_nonneg cell q hγ0 hγ1 hc1) (cellDensity_le_sum q hγ0 hγ1 hc0 hc1)

end Weight

namespace SmoothsWithinCells

variable {R : HarmonicRule E a}



theorem isMixture_nextOpinion (h : SmoothsWithinCells R cell c) (hcell : Measurable cell)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    IsMixture (nextOpinion R.opinion n x) (R.opinion n x)
      (cellDensity cell (R.opinion n x) (a + n + 1)⁻¹ c) Kernel.id :=
  isMixture_of_density_atom hcell (by positivity)
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hc0 hc1
    (fun y => h.cell_pos n x (cell y))
    fun y => h.opinion_snoc_eq_withDensity hcell hc1 ha n x y




theorem isReversible_nextOpinion [Fintype J] (h : SmoothsWithinCells R cell c)
    (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    (nextOpinion R.opinion n x).IsReversible (R.opinion n x) :=
  isReversible_of_density_atom hcell (by positivity)
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hc0 hc1
    (fun y => h.cell_pos n x (cell y))
    fun y => h.opinion_snoc_eq_withDensity hcell hc1 ha n x y

 
theorem isStationaryAt_opinion [Fintype J] (h : SmoothsWithinCells R cell c)
    (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    IsStationaryAt R.opinion n x :=
  (h.isReversible_nextOpinion hcell hc0 hc1 ha n x).invariant



theorem isCid_of_isReversible [StandardBorelSpace E] [Nonempty E] [Fintype J]
    (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : 0 < a) : IsCid R.workingLaw :=
  (isCid_iff_stationary R.workingLaw_predicts).2
    ⟨h.isStationaryAt_opinion hcell hc0 hc1 ha 0 Fin.elim0,
      fun n => ae_of_all _ fun x => h.isStationaryAt_opinion hcell hc0 hc1 ha (n + 1) x⟩

 
theorem cellDensity_le_inv_min [Fintype J] [Nonempty J] (h : SmoothsWithinCells R cell c)
    (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (y z : E) : cellDensity cell (R.opinion n x) (a + n + 1)⁻¹ c y z ≤
      1 + (Finset.univ.inf' Finset.univ_nonempty fun j =>
        a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {j}))⁻¹ := by
  refine (h.cellDensity_le hcell hc0 hc1 ha n x y z).trans (add_le_add le_rfl ?_)
  exact inv_anti₀ ((Finset.lt_inf'_iff _).2 fun j _ =>
    mul_pos ha (measureReal_cell_pos (h.cell_pos 0 _ j))) (Finset.inf'_le _ (Finset.mem_univ _))

 
theorem smoothing_of_zero (h : SmoothsWithinCells R cell 0) (hcell : Measurable cell)
    (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    R.smoothing n (x, y) = (R.opinion 0 (Fin.elim0 : Fin 0 → E))[|cell ⁻¹' {cell y}] := by
  rw [h.smoothing_eq, ENNReal.ofReal_zero, zero_smul, zero_add, sub_zero, ENNReal.ofReal_one,
    one_smul, h.cond_opinion_of_zero hcell ha n x]



theorem usesKernel_of_zero [Fintype J] (h : SmoothsWithinCells R cell 0)
    (hcell : Measurable cell) (ha : 0 < a)
    [PositiveCells (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell] :
    UsesKernel R (partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell) :=
  fun n x y => h.smoothing_of_zero hcell ha n x y

 
theorem opinion_of_zero [Fintype J] (h : SmoothsWithinCells R cell 0) (hcell : Measurable cell)
    (ha : 0 < a) [PositiveCells (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell] (n : ℕ)
    (x : Fin n → E) : R.opinion n x = cellOpinion (R.opinion 0 Fin.elim0)
      (partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell) a n x :=
  (h.usesKernel_of_zero hcell ha).opinion_eq ha n x

end SmoothsWithinCells

end CovarianceLoss.ContinuationLimit
