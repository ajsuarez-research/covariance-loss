import CovarianceLoss.CellStreams.LabelPath
import CovarianceLoss.CellStreams.PredictiveStreams
import CovarianceLoss.GaussianInterval.EmpiricalUrn




















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u v

section Process

variable {E : Type u} [MeasurableSpace E] {b c : ℝ} (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
  (S : ProbabilityMeasure E)



noncomputable def processRule : HarmonicRule E b :=
  withinCellRule (cell := fun _ : E => ()) hb S measurable_const hc0 hc1

theorem smoothsWithinCells_processRule :
    SmoothsWithinCells (processRule hb hc0 hc1 S) (fun _ => ()) c :=
  smoothsWithinCells_withinCellRule hb S measurable_const hc0 hc1 fun _ => by simp

 
theorem processRule_opinion (y : ℕ → E) (m : ℕ) :
    (processRule hb hc0 hc1 S).opinion m (samplePrefix m y) = localState b c S y m := by
  have hu : (fun _ : E => ()) ⁻¹' {()} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  have h := smoothsWithinCells_processRule hb hc0 hc1 S
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := h.cond_opinion_snoc measurable_const hc0 hc1 hb m (samplePrefix m y) (y := y m)
      (j := ()) rfl
    rw [hu, cond_univ, cond_univ, probReal_univ, mul_one, ih] at h1
    rw [samplePrefix_succ, h1, localState_succ]

variable [StandardBorelSpace E] [Nonempty E]

 
noncomputable def processLaw : Measure (ℕ → E) := (processRule hb hc0 hc1 S).workingLaw

instance : IsProbabilityMeasure (processLaw hb hc0 hc1 S) := by
  unfold processLaw
  infer_instance

 
theorem processLaw_predicts (m : ℕ) : HasCondDistrib (fun y => y m) (samplePrefix m)
    ((processRule hb hc0 hc1 S).opinion m) (processLaw hb hc0 hc1 S) :=
  (processRule hb hc0 hc1 S).workingLaw_predicts m

omit [StandardBorelSpace E] [Nonempty E] in
theorem localState_eq_zero {S₀ : Measure E} {A : Set E} (hA : MeasurableSet A) (h0 : S₀ A = 0)
    {y : ℕ → E} {m : ℕ} (hy : ∀ i < m, y i ∉ A) : localState b c S₀ y m A = 0 := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    rw [localState_succ, add_apply, smul_apply, smul_apply, ih fun i hi => hy i (by omega),
      Measure.dirac_apply' _ hA, Set.indicator_of_notMem (hy m (by omega)), smul_zero, smul_zero,
      add_zero]

 
theorem ae_mem_process {A : Set E} (hA : MeasurableSet A) (h0 : (S : Measure E) Aᶜ = 0) :
    ∀ᵐ y ∂processLaw hb hc0 hc1 S, ∀ m, y m ∈ A := by
  refine ae_all_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 : ∀ᵐ y ∂processLaw hb hc0 hc1 S, ∀ i < m, y i ∈ A := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : i < m
      · exact (ih i hi).mono fun _ hy _ => hy
      · exact ae_of_all _ fun _ hi' => absurd hi' hi
    have hi1 : Measurable (Aᶜ.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hA.compl
    have h2 := lintegral_draw (processLaw_predicts hb hc0 hc1 S m)
      (f := fun _ e => Aᶜ.indicator (1 : E → ℝ≥0∞) e) (hi1.comp measurable_snd) fun _ _ _ _ => rfl
    have h3 : ∫⁻ y, Aᶜ.indicator (1 : E → ℝ≥0∞) (y m) ∂processLaw hb hc0 hc1 S = 0 := by
      rw [h2, ← lintegral_zero (μ := processLaw hb hc0 hc1 S)]
      refine lintegral_congr_ae ?_
      filter_upwards [h1] with y hy
      rw [lintegral_indicator_one hA.compl, processRule_opinion]
      exact localState_eq_zero hA.compl h0 fun i hi => not_not_intro (hy i hi)
    have hm : Measurable fun y : ℕ → E => Aᶜ.indicator (1 : E → ℝ≥0∞) (y m) :=
      hi1.comp (measurable_pi_apply m)
    filter_upwards [(lintegral_eq_zero_iff hm).1 h3] with y hy
    by_contra hy'
    rw [Set.indicator_of_mem (Set.mem_compl hy')] at hy
    exact one_ne_zero hy

end Process

section Urn

variable {J : Type v} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {s : ℝ}
  (hs : 0 < s) (ν : Measure J) [IsProbabilityMeasure ν]

omit [Fintype J] in
 
theorem smoothsWithinCells_urn (hν : ∀ j, ν {j} ≠ 0) :
    SmoothsWithinCells (polyaRule ν hs) (id : J → J) 1 := by
  refine ⟨fun k z j => ?_, fun k z i => ?_⟩
  · refine opinion_ne_zero _ hs ?_ k z
    have h1 : (polyaRule ν hs).opinion 0 Fin.elim0 = ν := by
      rw [polyaRule_opinion]
      simp [hs.ne']
    rw [h1]
    exact hν j
  · rw [polyaRule_smoothing, sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_smul, zero_smul,
      add_zero]

omit [Fintype J] in


theorem urn_opinion [DecidableEq J] (hν : ∀ j, ν {j} ≠ 0) (l : ℕ → J) (k : ℕ) (j : J) :
    (s + k) * ((polyaRule ν hs).opinion k (samplePrefix k l)).real {j} =
      s * ν.real {j} + visits l j k := by
  have h1 := (smoothsWithinCells_urn hs ν hν).measureReal_opinion_prefix measurable_id zero_le_one
    le_rfl hs l j k
  have h2 : (polyaRule ν hs).opinion 0 (samplePrefix 0 l) = ν := by
    rw [polyaRule_opinion]
    simp [hs.ne']
  rw [Set.preimage_id, h2] at h1
  rw [h1, ← sum_indicator_labels]

end Urn

section Rule

variable {E : Type u} [MeasurableSpace E] {J : Type v} [MeasurableSpace J]
  [MeasurableSingletonClass J] {cell : E → J} {a c : ℝ} {R : HarmonicRule E a}

 
noncomputable def currentMass (R : HarmonicRule E a) (cell : E → J) {n : ℕ} (x : Fin n → E)
    (j : J) : ℝ :=
  (a + n) * (R.opinion n x).real (cell ⁻¹' {j})

variable (h : SmoothsWithinCells R cell c)

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
include h in
theorem currentMass_pos (ha : 0 < a) {n : ℕ} (x : Fin n → E) (j : J) :
    0 < currentMass R cell x j :=
  mul_pos (by positivity) (ENNReal.toReal_pos (h.cell_pos n x j) (measure_ne_top _ _))

 
noncomputable def currentLaw {n : ℕ} (x : Fin n → E) (j : J) : ProbabilityMeasure E :=
  ⟨(R.opinion n x)[|cell ⁻¹' {j}], cond_isProbabilityMeasure (h.cell_pos n x j)⟩

variable [DecidableEq J] (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) {n : ℕ}
  (x : Fin n → E) {l : ℕ → J} {y : J → ℕ → E} (hy : ∀ j m, cell (y j m) = j)
include h hcell hc0 hc1 ha hy

omit [MeasurableSpace E] [MeasurableSpace J] [MeasurableSingletonClass J] h hcell hc0 hc1 ha hy in
theorem append_samplePrefix_succ (ω : ℕ → E) (k : ℕ) :
    Fin.append x (samplePrefix (k + 1) ω) =
      Fin.snoc (α := fun _ => E) (Fin.append x (samplePrefix k ω)) (ω k) := by
  rw [samplePrefix_succ, Fin.append_snoc]

 
theorem mass_append_realize (j : J) (k : ℕ) :
    (a + (n + k : ℕ)) *
        (R.opinion (n + k) (Fin.append x (samplePrefix k (realize l y)))).real (cell ⁻¹' {j}) =
      currentMass R cell x j + visits l j k := by
  induction k with
  | zero =>
    rw [visits_zero, Subsingleton.elim (samplePrefix 0 (realize l y)) Fin.elim0, Fin.append_elim0]
    simp [currentMass]
  | succ k ih =>
    have h1 := h.measureReal_opinion_snoc hcell hc0 hc1 ha (n + k)
      (Fin.append x (samplePrefix k (realize l y))) (realize l y k) j
    rw [ih, ← append_samplePrefix_succ] at h1
    have h2 : (cell ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) (realize l y k) =
        ((if l k = j then 1 else 0 : ℕ) : ℝ) := by
      have h3 := cell_realize (l := l) hy k
      by_cases h4 : l k = j
      · rw [ite_eq_left h4, Set.indicator_of_mem (by rw [Set.mem_preimage, h3]; exact h4),
          Nat.cast_one]
      · rw [ite_eq_right h4, Set.indicator_of_notMem (by rw [Set.mem_preimage, h3]; exact h4),
          Nat.cast_zero]
    have h5 : a + ((n + (k + 1) : ℕ) : ℝ) = a + ((n + k : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [h5, visits_succ, Nat.cast_add (visits l j k), ← h2]
    exact h1.trans (add_assoc _ _ _)

 
theorem cond_append_realize (j : J) (k : ℕ) :
    (R.opinion (n + k) (Fin.append x (samplePrefix k (realize l y))))[|cell ⁻¹' {j}] =
      localState (currentMass R cell x j) c (currentLaw h x j) (y j) (visits l j k) := by
  induction k with
  | zero =>
    rw [visits_zero, Subsingleton.elim (samplePrefix 0 (realize l y)) Fin.elim0, Fin.append_elim0]
    rfl
  | succ k ih =>
    rw [append_samplePrefix_succ]
    by_cases hj : l k = j
    · have h1 : cell (realize l y k) = j := (cell_realize hy k).trans hj
      have h2 : realize l y k = y j (visits l j k) := by rw [realize, hj]
      refine (h.cond_opinion_snoc hcell hc0 hc1 ha (n + k) _ h1).trans ?_
      rw [mass_append_realize h hcell hc0 hc1 ha x hy, ih, visits_succ, ite_eq_left hj,
        localState_succ, h2]
    · have h1 : cell (realize l y k) ≠ j := by rwa [cell_realize hy k]
      refine (h.cond_opinion_snoc_of_ne hcell hc0 hc1 ha (n + k) _ h1).trans ?_
      rw [ih, visits_succ, ite_eq_right hj, add_zero]

end Rule

section Law

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {cell : E → J} {a c : ℝ} {R : HarmonicRule E a} (h : SmoothsWithinCells R cell c)
  (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) {n : ℕ} (x : Fin n → E)

 
noncomputable def currentLabel (R : HarmonicRule E a) (cell : E → J) (x : Fin n → E) : Measure J :=
  (R.opinion n x).map cell

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSingletonClass J] in
include hcell in
theorem isProbabilityMeasure_currentLabel : IsProbabilityMeasure (currentLabel R cell x) :=
  (Measure.isProbabilityMeasure_map_iff hcell.aemeasurable).2 inferInstance

 
noncomputable def urnLaw : Measure (ℕ → J) :=
  have := isProbabilityMeasure_currentLabel (R := R) hcell x
  (polyaRule (currentLabel R cell x) (a := a + n) (by positivity)).workingLaw

omit [StandardBorelSpace E] [Nonempty E] [DecidableEq J] in
instance : IsProbabilityMeasure (urnLaw (R := R) hcell ha x) := by
  unfold urnLaw
  infer_instance

 
noncomputable def processesLaw : Measure (J → ℕ → E) :=
  Measure.infinitePi fun j =>
    processLaw (currentMass_pos h ha x j) hc0 hc1 (currentLaw h x j)

omit [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] in
instance : IsProbabilityMeasure (processesLaw h hc0 hc1 ha x) := by
  unfold processesLaw
  infer_instance

omit [DecidableEq J] [Nonempty J] in
include hcell in
 
theorem ae_mem_cells_process : ∀ᵐ y ∂processesLaw h hc0 hc1 ha x, ∀ j m, cell (y j m) = j := by
  refine ae_all_iff.2 fun j => ?_
  have hj : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  have h0 : ((currentLaw h x j : ProbabilityMeasure E) : Measure E) (cell ⁻¹' {j})ᶜ = 0 := by
    change (R.opinion n x)[|cell ⁻¹' {j}] (cell ⁻¹' {j})ᶜ = 0
    rw [cond_apply hj, Set.inter_compl_self, measure_empty, mul_zero]
  have h1 := ae_mem_process (currentMass_pos h ha x j) hc0 hc1 (currentLaw h x j) hj h0
  have h2 : (processesLaw h hc0 hc1 ha x).map (fun y => y j) =
      processLaw (currentMass_pos h ha x j) hc0 hc1 (currentLaw h x j) :=
    Measure.infinitePi_map_eval _ j
  rw [← h2] at h1
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h1





theorem map_realize_continuation :
    ((urnLaw (R := R) hcell ha x).prod (processesLaw h hc0 hc1 ha x)).map
      (fun p => realize p.1 p.2) = continuation (R.future n) x := by
  have hν := isProbabilityMeasure_currentLabel (R := R) hcell x
  have hs : 0 < a + n := by positivity
  have hν1 (j : J) : currentLabel R cell x {j} = R.opinion n x (cell ⁻¹' {j}) :=
    Measure.map_apply hcell (measurableSet_singleton j)
  have hν0 (j : J) : currentLabel R cell x {j} ≠ 0 := by
    rw [hν1]
    exact h.cell_pos n x j
  have hν2 (j : J) : (a + n) * (currentLabel R cell x).real {j} = currentMass R cell x j := by
    rw [currentMass, Measure.real, hν1]
    rfl
  let q : (k : ℕ) → Kernel (Fin k → E) E := fun k =>
    (R.future n k).comap (fun z => (x, z)) measurable_prodMk_left
  have hq (k : ℕ) : IsMarkovKernel (q k) := by
    unfold q
    infer_instance
  have hr : Measurable fun p : (ℕ → J) × (J → ℕ → E) => realize p.1 p.2 := measurable_realize
  have hprob : IsProbabilityMeasure (((urnLaw (R := R) hcell ha x).prod
      (processesLaw h hc0 hc1 ha x)).map fun p => realize p.1 p.2) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  refine eq_continuation fun k => ?_
  have h1 := realize_predicts (U := urnLaw (R := R) hcell ha x)
    (K := fun j => processLaw (currentMass_pos h ha x j) hc0 hc1 (currentLaw h x j))
    (κ := fun j => (processRule (currentMass_pos h ha x j) hc0 hc1 (currentLaw h x j)).opinion)
    (w := (polyaRule (currentLabel R cell x) hs).opinion) (q := q)
    (fun j m => processLaw_predicts _ hc0 hc1 _ m)
    (fun k => (polyaRule (currentLabel R cell x) hs).workingLaw_predicts k) ?_ k
  · have h2 := h1.comp_right
    refine ⟨((measurable_withStart x k).prodMk (measurable_pi_apply k)).aemeasurable, ?_⟩
    rw [Measure.map_map ((measurable_withStart x k).prodMk (measurable_pi_apply k)) hr,
      Measure.map_map (measurable_withStart x k) hr]
    exact h2.map_eq
  · filter_upwards [ae_mem_cells_process h hcell hc0 hc1 ha x] with y hy l k s hs'
    have h2 := mass_append_realize h hcell hc0 hc1 ha x (l := l) hy (k := k)
    have h3 := cond_append_realize h hcell hc0 hc1 ha x (l := l) hy (k := k)
    have h4 := urn_opinion hs (currentLabel R cell x) hν0 l k
    have h5 : 0 < a + n + k := by positivity
    have h6 (j : J) : (polyaRule (currentLabel R cell x) hs).opinion k (samplePrefix k l) {j} =
        R.opinion (n + k) (Fin.append x (samplePrefix k (realize l y))) (cell ⁻¹' {j}) := by
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
      refine mul_left_cancel₀ h5.ne' ((h4 j).trans ?_)
      rw [hν2, ← h2 j, Nat.cast_add, ← add_assoc]
      rfl
    change _ = R.opinion (n + k) (Fin.append x (samplePrefix k (realize l y))) s
    conv_rhs => rw [← sum_meas_smul_cond_fiber hcell
      (R.opinion (n + k) (Fin.append x (samplePrefix k (realize l y))))]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h6, processRule_opinion, h3]

end Law

end CovarianceLoss.CellStreams
