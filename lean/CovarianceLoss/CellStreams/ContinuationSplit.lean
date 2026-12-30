import CovarianceLoss.CellStreams.UrnRealization
import CovarianceLoss.ContinuationLimit.WithinCellLinear
import CovarianceLoss.GaussianInterval.DirichletLimit




















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.Dirichlet (gammaNormalizedLaw gammaNormalized gammaVectorMeasure
  ae_gammaVector_pos ae_gammaTotal_pos measurable_gammaNormalized gammaTotal)
open scoped ENNReal Topology

universe u v

section Start

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

 
theorem future_elim0 (k : ℕ) (y : ℕ → E) :
    R.future 0 k (withStart Fin.elim0 k y) = R.opinion k (samplePrefix k y) := by
  have h1 : Fin.append (Fin.elim0 : Fin 0 → E) (samplePrefix k y) = samplePrefix (0 + k) y := by
    rw [Fin.elim0_append]
    rfl
  have h2 : ∀ m, m = k → R.opinion m (samplePrefix m y) = R.opinion k (samplePrefix k y) := by
    rintro m rfl
    rfl
  change R.opinion (0 + k) (Fin.append Fin.elim0 (samplePrefix k y)) = _
  rw [h1]
  exact h2 _ (Nat.zero_add k)

end Start

section Urn

variable {J : Type v} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [Nonempty J]
  {s : ℝ} (hs : 0 < s) (ν : Measure J) [IsProbabilityMeasure ν]

 
noncomputable def urnLimit (l : ℕ → J) (j : J) : ℝ :=
  cellLimit ((polyaRule ν hs).future 0) (id : J → J) Fin.elim0 l j

omit [Fintype J] [Nonempty J] in
theorem measurable_urnLimit : Measurable (urnLimit hs ν) :=
  measurable_cellLimit measurable_id _

 
theorem map_urnLimit : (polyaRule ν hs).workingLaw.map (urnLimit hs ν) =
    gammaNormalizedLaw fun j => s * ν.real {j} := by
  have h1 : 0 < s + (0 : ℕ) := by simpa using hs
  have h2 := map_cellLimit ((polyaRule ν hs).harmonicSteps 0) h1 (c := (id : J → J)) measurable_id
    ((keeps_polyaRule ν hs id).keepsCells 0) Fin.elim0
  have h3 : (polyaRule ν hs).opinion 0 Fin.elim0 = ν := by
    rw [polyaRule_opinion]
    simp [hs.ne']
  rw [workingLaw_eq_continuation]
  refine h2.trans ?_
  rw [future_zero, h3]
  simp only [Nat.cast_zero, add_zero, Set.preimage_id]

 
theorem ae_tendsto_urn : ∀ᵐ l ∂(polyaRule ν hs).workingLaw, ∀ j,
    Tendsto (fun k => ((polyaRule ν hs).opinion k (samplePrefix k l)).real {j}) atTop
      (𝓝 (urnLimit hs ν l j)) := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : (0 : ℝ) ≤ s + (0 : ℕ) := by simpa using hs.le
  have h2 := ((polyaRule ν hs).harmonicSteps 0).ae_tendsto_pathTerminal h1
    (measurable_one.indicator (measurableSet_singleton j)) (abs_indicator_one_le _) Fin.elim0
  rw [workingLaw_eq_continuation]
  filter_upwards [h2] with l hl
  refine hl.congr fun k => ?_
  rw [pathMean, integral_indicator_one (measurableSet_singleton j), future_elim0]

 
theorem ae_urnLimit_pos (hν : ∀ j, ν {j} ≠ 0) :
    ∀ᵐ l ∂(polyaRule ν hs).workingLaw, ∀ j, 0 < urnLimit hs ν l j := by
  have hα (j : J) : 0 < s * ν.real {j} :=
    mul_pos hs (ENNReal.toReal_pos (hν j) (measure_ne_top _ _))
  have h1 : ∀ᵐ w ∂gammaNormalizedLaw fun j => s * ν.real {j}, ∀ j, 0 < w j := by
    have hm : MeasurableSet {w : J → ℝ | ∀ j, 0 < w j} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
    rw [gammaNormalizedLaw, ae_map_iff measurable_gammaNormalized.aemeasurable hm]
    filter_upwards [ae_all_iff.2 fun j => ae_gammaVector_pos (fun i => (hα i).le) (hα j),
      ae_gammaTotal_pos (fun i => (hα i).le)
        (Finset.sum_pos (fun i _ => hα i) Finset.univ_nonempty)] with w hw1 hw2 j
    exact div_pos (hw1 j) hw2
  rw [← map_urnLimit hs ν] at h1
  exact ae_of_ae_map (measurable_urnLimit hs ν).aemeasurable h1

end Urn

section Visits

variable {J : Type v} [Fintype J] [DecidableEq J] {b : J → ℝ}

 
theorem tendsto_visits_of_weight (hb : ∀ j, 0 < b j) {l : ℕ → J} {j : J} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun k => cellWeight b l k j) atTop (𝓝 w)) : Tendsto (visits l j) atTop atTop := by
  have hs : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => (hb i).le
  have h1 : Tendsto (fun k : ℕ => ∑ i, b i + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => cellWeight b l k j * (∑ i, b i + (k : ℝ)) - b j) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (h.pos_mul_atTop hw h1)
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h3 : ∑ i, b i + (k : ℝ) ≠ 0 := by positivity
  rw [cellWeight, div_mul_cancel₀ _ h3, add_sub_cancel_left]

end Visits

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {cell : E → J} {a c : ℝ} {R : HarmonicRule E a} (h : SmoothsWithinCells R cell c)
  (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) {n : ℕ} (x : Fin n → E)

omit [StandardBorelSpace E] [Nonempty E] [DecidableEq J] [Nonempty J] in
include hcell in
 
theorem sum_currentMass : ∑ j, currentMass R cell x j = a + n :=
  sum_scaled_weight hcell (R.opinion n x) (a + n)

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [DecidableEq J] [Nonempty J] in
include hcell in
theorem mul_currentLabel (j : J) :
    (a + n) * (currentLabel R cell x).real {j} = currentMass R cell x j := by
  rw [currentMass, currentLabel, map_measureReal_apply hcell (measurableSet_singleton j)]

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [DecidableEq J] [Nonempty J] in
include h hcell in
theorem currentLabel_ne_zero (j : J) : currentLabel R cell x {j} ≠ 0 := by
  rw [currentLabel, Measure.map_apply hcell (measurableSet_singleton j)]
  exact h.cell_pos n x j

 
noncomputable def limitWeight (l : ℕ → J) (j : J) : ℝ :=
  have := isProbabilityMeasure_currentLabel (R := R) hcell x
  urnLimit (s := a + n) (by positivity) (currentLabel R cell x) l j

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [DecidableEq J] [Nonempty J] in
theorem measurable_limitWeight : Measurable (limitWeight (R := R) hcell ha x) := by
  have := isProbabilityMeasure_currentLabel (R := R) hcell x
  exact measurable_urnLimit (by positivity) (currentLabel R cell x)

omit [StandardBorelSpace E] [Nonempty E] [DecidableEq J] in


theorem map_limitWeight : (urnLaw (R := R) hcell ha x).map (limitWeight (R := R) hcell ha x) =
    gammaNormalizedLaw (currentMass R cell x) := by
  have := isProbabilityMeasure_currentLabel (R := R) hcell x
  refine (map_urnLimit (s := a + n) (by positivity) (currentLabel R cell x)).trans ?_
  congr 1
  funext j
  exact mul_currentLabel hcell x j

omit [StandardBorelSpace E] [Nonempty E] in
include h in
 
theorem ae_tendsto_limitWeight : ∀ᵐ l ∂urnLaw (R := R) hcell ha x, ∀ j,
    Tendsto (fun k => cellWeight (currentMass R cell x) l k j) atTop
      (𝓝 (limitWeight (R := R) hcell ha x l j)) := by
  have := isProbabilityMeasure_currentLabel (R := R) hcell x
  have hs : 0 < a + n := by positivity
  filter_upwards [ae_tendsto_urn hs (currentLabel R cell x)] with l hl j
  refine (hl j).congr fun k => ?_
  have h1 := urn_opinion hs (currentLabel R cell x) (currentLabel_ne_zero h hcell x) l k j
  have h2 : 0 < a + n + k := by positivity
  rw [cellWeight, sum_currentMass hcell x, eq_div_iff h2.ne', mul_comm, h1, mul_currentLabel hcell]

omit [StandardBorelSpace E] [Nonempty E] [DecidableEq J] in
include h in
 
theorem ae_limitWeight_pos : ∀ᵐ l ∂urnLaw (R := R) hcell ha x, ∀ j,
    0 < limitWeight (R := R) hcell ha x l j := by
  have := isProbabilityMeasure_currentLabel (R := R) hcell x
  exact ae_urnLimit_pos (by positivity) (currentLabel R cell x) (currentLabel_ne_zero h hcell x)

omit [StandardBorelSpace E] [Nonempty E] in
include h in
 
theorem ae_tendsto_visits_urn : ∀ᵐ l ∂urnLaw (R := R) hcell ha x, ∀ j,
    Tendsto (visits l j) atTop atTop := by
  filter_upwards [ae_tendsto_limitWeight h hcell ha x, ae_limitWeight_pos h hcell ha x]
    with l h1 h2 j
  exact tendsto_visits_of_weight (currentMass_pos h ha x) (h2 j) (h1 j)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B : ℝ}

 
noncomputable def processTerminal (Φ : E → H) (j : J) (y : ℕ → E) : H :=
  (processRule (currentMass_pos h ha x j) hc0 hc1 (currentLaw h x j)).terminalFeature Φ 0
    Fin.elim0 y

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem stronglyMeasurable_processTerminal (hΦ : StronglyMeasurable Φ) (j : J) :
    StronglyMeasurable (processTerminal h hc0 hc1 ha x Φ j) :=
  HarmonicRule.stronglyMeasurable_terminalFeature _ hΦ 0 Fin.elim0

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem ae_tendsto_processTerminal (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ y ∂processesLaw h hc0 hc1 ha x, ∀ j,
      Tendsto (fun m => ∫ z, Φ z ∂localState (currentMass R cell x j) c (currentLaw h x j) (y j) m)
        atTop (𝓝 (processTerminal h hc0 hc1 ha x Φ j (y j))) := by
  refine ae_all_iff.2 fun j => ?_
  have hb := currentMass_pos h ha x j
  have h1 := (processRule hb hc0 hc1 (currentLaw h x j)).tendsto_terminalFeature hb 0 Fin.elim0 hΦ
    (integrable_of_norm_le hΦ hB _)
  rw [← workingLaw_eq_continuation] at h1
  have h2 : (processesLaw h hc0 hc1 ha x).map (fun y => y j) =
      (processRule hb hc0 hc1 (currentLaw h x j)).workingLaw :=
    Measure.infinitePi_map_eval _ j
  rw [← h2] at h1
  filter_upwards [ae_of_ae_map (measurable_pi_apply j).aemeasurable h1] with y hy
  refine hy.congr fun m => ?_
  rw [future_elim0, processRule_opinion]

omit [Nonempty J] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
include h hcell hc0 hc1 ha in
 
theorem integral_future_realize (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {l : ℕ → J}
    {y : J → ℕ → E} (hy : ∀ j m, cell (y j m) = j) (k : ℕ) :
    ∫ z, Φ z ∂R.future n k (withStart x k (realize l y)) =
      ∑ j, cellWeight (currentMass R cell x) l k j •
        ∫ z, Φ z ∂localState (currentMass R cell x j) c (currentLaw h x j) (y j)
          (visits l j k) := by
  change ∫ z, Φ z ∂R.opinion (n + k) (Fin.append x (samplePrefix k (realize l y))) = _
  rw [integral_eq_sum_smul_cond hcell _ (h.cell_pos _ _) (integrable_of_norm_le hΦ hB _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := mass_append_realize h hcell hc0 hc1 ha x (l := l) hy j k
  have h2 : 0 < a + n + k := by positivity
  rw [cond_append_realize h hcell hc0 hc1 ha x hy, cellWeight, sum_currentMass hcell x, ← h1,
    Nat.cast_add, ← add_assoc, mul_div_cancel_left₀ _ h2.ne']



theorem terminalFeature_realize (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ p ∂(urnLaw (R := R) hcell ha x).prod (processesLaw h hc0 hc1 ha x),
      R.terminalFeature Φ n x (realize p.1 p.2) =
        ∑ j, limitWeight (R := R) hcell ha x p.1 j •
          processTerminal h hc0 hc1 ha x Φ j (p.2 j) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tendsto_limitWeight h hcell ha x),
    Measure.quasiMeasurePreserving_fst.ae (ae_tendsto_visits_urn h hcell ha x),
    Measure.quasiMeasurePreserving_snd.ae (ae_tendsto_processTerminal h hc0 hc1 ha x hΦ hB),
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_cells_process h hcell hc0 hc1 ha x)]
    with p h1 h2 h3 h4
  refine Tendsto.limUnder_eq ?_
  simp only [integral_future_realize h hcell hc0 hc1 ha x hΦ hB h4]
  exact tendsto_finsetSum _ fun j _ => (h1 j).smul ((h3 j).comp (h2 j))




theorem scaledError_realize_continuation (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ p ∂(urnLaw (R := R) hcell ha x).prod (processesLaw h hc0 hc1 ha x),
      √(n : ℝ) • (R.terminalFeature Φ n x (realize p.1 p.2) - ∫ z, Φ z ∂R.opinion n x) =
        ∑ j, (√(n : ℝ) * (limitWeight (R := R) hcell ha x p.1 j -
            (R.opinion n x).real (cell ⁻¹' {j}))) • ∫ z, Φ z ∂(currentLaw h x j : Measure E) +
          ∑ j, (√(n : ℝ) * limitWeight (R := R) hcell ha x p.1 j) •
            (processTerminal h hc0 hc1 ha x Φ j (p.2 j) -
              ∫ z, Φ z ∂(currentLaw h x j : Measure E)) := by
  filter_upwards [terminalFeature_realize h hcell hc0 hc1 ha x hΦ hB] with p hp
  rw [hp, integral_eq_sum_smul_cond hcell _ (h.cell_pos n x) (integrable_of_norm_le hΦ hB _),
    ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ • (_ • _ - _ • ∫ z, Φ z ∂(currentLaw h x j : Measure E)) = _
  module



theorem scaledFeatureLaw_eq_map (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    (R.scaledFeatureLaw Φ n x : Measure H) =
      ((urnLaw (R := R) hcell ha x).prod (processesLaw h hc0 hc1 ha x)).map fun p =>
        ∑ j, (√(n : ℝ) * (limitWeight (R := R) hcell ha x p.1 j -
            (R.opinion n x).real (cell ⁻¹' {j}))) • ∫ z, Φ z ∂(currentLaw h x j : Measure E) +
          ∑ j, (√(n : ℝ) * limitWeight (R := R) hcell ha x p.1 j) •
            (processTerminal h hc0 hc1 ha x Φ j (p.2 j) -
              ∫ z, Φ z ∂(currentLaw h x j : Measure E)) := by
  have h1 : Measurable fun y => √(n : ℝ) • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x) :=
    measurable_scaledError R hΦ n n x
  have h2 : (R.scaledFeatureLaw Φ n x : Measure H) = (continuation (R.future n) x).map
      fun y => √(n : ℝ) • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x) :=
    errorLaw_self R hΦ n x
  rw [h2, ← map_realize_continuation h hcell hc0 hc1 ha x, Measure.map_map h1 measurable_realize]
  exact Measure.map_congr (scaledError_realize_continuation h hcell hc0 hc1 ha x hΦ hB)

end Rule

end CovarianceLoss.CellStreams
