import CovarianceLoss.GaussianInterval.PartitionKernel














namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal

universe u v



structure StateSmoother (E : Type u) [MeasurableSpace E] where
   
  kernel : Kernel (ProbabilityMeasure E × E) E
  markov : IsMarkovKernel kernel
  invariant : ∀ q : ProbabilityMeasure E, kernel.sectR q ∘ₘ (q : Measure E) = q

attribute [instance] StateSmoother.markov

namespace StateSmoother

variable {E : Type u} [MeasurableSpace E] (S : StateSmoother E) {a : ℝ}

 
noncomputable def step (a : ℝ) (n : ℕ) (q : ProbabilityMeasure E) (y : E) : Measure E :=
  ENNReal.ofReal (1 - (a + n + 1)⁻¹) • (q : Measure E) +
    ENNReal.ofReal (a + n + 1)⁻¹ • S.kernel (q, y)

theorem isProbabilityMeasure_step (ha : 0 < a) (n : ℕ) (q : ProbabilityMeasure E) (y : E) :
    IsProbabilityMeasure (S.step a n q y) := by
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
  refine ⟨?_⟩
  rw [step, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) h2,
    sub_add_cancel, ENNReal.ofReal_one]

theorem measurable_step (n : ℕ) :
    Measurable fun p : ProbabilityMeasure E × E => S.step a n p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [step, add_apply, smul_apply, smul_eq_mul]
  exact (((Measure.measurable_coe hs).comp
    (measurable_subtypeVal.comp measurable_fst)).const_mul _).add
      ((S.kernel.measurable_coe hs).const_mul _)



noncomputable def state (ha : 0 < a) (q₀ : ProbabilityMeasure E) :
    (n : ℕ) → (Fin n → E) → ProbabilityMeasure E
  | 0, _ => q₀
  | n + 1, x => ⟨S.step a n (state ha q₀ n (Fin.init x)) (x (Fin.last n)),
      S.isProbabilityMeasure_step ha n _ _⟩

theorem state_snoc (ha : 0 < a) (q₀ : ProbabilityMeasure E) (n : ℕ) (x : Fin n → E) (y : E) :
    (S.state ha q₀ (n + 1) (Fin.snoc (α := fun _ => E) x y) : Measure E) =
      S.step a n (S.state ha q₀ n x) y := by
  simp [state]

theorem measurable_state (ha : 0 < a) (q₀ : ProbabilityMeasure E) (n : ℕ) :
    Measurable (S.state ha q₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun x : Fin (n + 1) → E =>
        (S.state ha q₀ n (Fin.init x), x (Fin.last n)) :=
      (ih.comp (Measurable.of_eval fun i => measurable_pi_apply _)).prodMk (measurable_pi_apply _)
    exact Measurable.subtype_mk ((S.measurable_step n).comp h1)

 
noncomputable def rule (ha : 0 < a) (q₀ : ProbabilityMeasure E) : HarmonicRule E a where
  opinion n := ⟨fun x => (S.state ha q₀ n x : Measure E),
    measurable_subtypeVal.comp (S.measurable_state ha q₀ n)⟩
  smoothing n := S.kernel.comap (fun p => (S.state ha q₀ n p.1, p.2))
    (((S.measurable_state ha q₀ n).comp measurable_fst).prodMk measurable_snd)
  markov_opinion n := ⟨fun x => (S.state ha q₀ n x).2⟩
  markov_smoothing _ := inferInstance
  invariant n x := S.invariant (S.state ha q₀ n x)
  update n x y := S.state_snoc ha q₀ n x y

theorem rule_opinion (ha : 0 < a) (q₀ : ProbabilityMeasure E) (n : ℕ) (x : Fin n → E) :
    (S.rule ha q₀).opinion n x = (S.state ha q₀ n x : Measure E) :=
  rfl

theorem rule_smoothing (ha : 0 < a) (q₀ : ProbabilityMeasure E) (n : ℕ) (x : Fin n → E) (y : E) :
    (S.rule ha q₀).smoothing n (x, y) = S.kernel (S.state ha q₀ n x, y) :=
  rfl

end StateSmoother

section WithinCell

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J]

open Classical in


noncomputable def cellLaw (cell : E → J) (q : ProbabilityMeasure E) (j : J) : Measure E :=
  if (q : Measure E) (cell ⁻¹' {j}) = 0 then q else (q : Measure E)[|cell ⁻¹' {j}]

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem cellLaw_of_ne_zero (cell : E → J) {q : ProbabilityMeasure E} {j : J}
    (h : (q : Measure E) (cell ⁻¹' {j}) ≠ 0) :
    cellLaw cell q j = (q : Measure E)[|cell ⁻¹' {j}] :=
  ite_eq_right h

instance (cell : E → J) (q : ProbabilityMeasure E) (j : J) :
    IsProbabilityMeasure (cellLaw cell q j) := by
  unfold cellLaw
  split_ifs with h
  · infer_instance
  · exact cond_isProbabilityMeasure h

theorem measurable_cellLaw {cell : E → J} (hcell : Measurable cell) :
    Measurable fun p : ProbabilityMeasure E × E => cellLaw cell p.1 (cell p.2) := by
  have h1 (j : J) : Measurable fun q : ProbabilityMeasure E => cellLaw cell q j := by
    have hj : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
    have h2 (s : Set E) (hs : MeasurableSet s) :
        Measurable fun q : ProbabilityMeasure E => (q : Measure E) s :=
      (Measure.measurable_coe hs).comp measurable_subtypeVal
    unfold cellLaw
    refine Measurable.ite (measurableSet_eq_fun (h2 _ hj) measurable_const) measurable_subtypeVal ?_
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [cond_apply hj]
    exact (h2 _ hj).inv.mul (h2 _ (hj.inter hs))
  have h3 : Measurable fun p : ProbabilityMeasure E × J => cellLaw cell p.1 p.2 :=
    measurable_from_prod_countable_left h1
  exact h3.comp (measurable_fst.prodMk (hcell.comp measurable_snd))



noncomputable def withinCellKernel {cell : E → J} (hcell : Measurable cell) (c : ℝ) :
    Kernel (ProbabilityMeasure E × E) E where
  toFun p := ENNReal.ofReal c • Measure.dirac p.2 + ENNReal.ofReal (1 - c) •
    cellLaw cell p.1 (cell p.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((((Measure.measurable_coe hs).comp Measure.measurable_dirac).comp
      measurable_snd).const_mul _).add
        (((Measure.measurable_coe hs).comp (measurable_cellLaw hcell)).const_mul _)

theorem withinCellKernel_apply {cell : E → J} (hcell : Measurable cell) (c : ℝ)
    (q : ProbabilityMeasure E) (y : E) : withinCellKernel hcell c (q, y) =
      ENNReal.ofReal c • Measure.dirac y + ENNReal.ofReal (1 - c) • cellLaw cell q (cell y) :=
  rfl

variable {cell : E → J} {c : ℝ}

theorem isMarkovKernel_withinCellKernel (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsMarkovKernel (withinCellKernel hcell c) := by
  refine ⟨fun p => ⟨?_⟩⟩
  rw [withinCellKernel_apply, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hc0 (sub_nonneg.2 hc1),
    add_sub_cancel, ENNReal.ofReal_one]

 
theorem lintegral_cellLaw (hcell : Measurable cell) (q : ProbabilityMeasure E) (s : Set E) :
    ∫⁻ x, cellLaw cell q (cell x) s ∂(q : Measure E) = (q : Measure E) s := by
  have h1 : ∫⁻ x, cellLaw cell q (cell x) s ∂(q : Measure E) =
      ∑ j, cellLaw cell q j s * (q : Measure E) (cell ⁻¹' {j}) := by
    rw [← lintegral_map (f := fun j => cellLaw cell q j s) (measurable_of_countable _) hcell,
      lintegral_fintype]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Measure.map_apply hcell (measurableSet_singleton j)]
  rw [h1]
  conv_rhs => rw [← sum_meas_smul_cond_fiber hcell (q : Measure E)]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne ((q : Measure E) (cell ⁻¹' {j})) 0 with h | h
  · rw [h, mul_zero, zero_mul]
  · rw [cellLaw_of_ne_zero cell h, mul_comm]

 
theorem withinCellKernel_invariant (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (q : ProbabilityMeasure E) :
    (withinCellKernel hcell c).sectR q ∘ₘ (q : Measure E) = q := by
  ext s hs
  have h1 : Measurable fun x => cellLaw cell q (cell x) s :=
    (Measure.measurable_coe hs).comp
      ((measurable_cellLaw hcell).comp (measurable_const.prodMk measurable_id))
  have h2 : Measurable fun x : E => Measure.dirac x s :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [Kernel.sectR_apply, withinCellKernel_apply, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_right _ (h1.const_mul _), lintegral_const_mul _ h1,
    lintegral_const_mul _ h2, lintegral_cellLaw hcell]
  simp only [Measure.dirac_apply' _ hs]
  rw [lintegral_indicator_one hs, ← add_mul, ← ENNReal.ofReal_add hc0 (sub_nonneg.2 hc1),
    add_sub_cancel, ENNReal.ofReal_one, one_mul]

 
noncomputable def withinCellSmoother (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    StateSmoother E where
  kernel := withinCellKernel hcell c
  markov := isMarkovKernel_withinCellKernel hcell hc0 hc1
  invariant := withinCellKernel_invariant hcell hc0 hc1

variable {a : ℝ}

 
noncomputable def withinCellRule (ha : 0 < a) (q₀ : ProbabilityMeasure E) (hcell : Measurable cell)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : HarmonicRule E a :=
  (withinCellSmoother hcell hc0 hc1).rule ha q₀



structure SmoothsWithinCells (R : HarmonicRule E a) (cell : E → J) (c : ℝ) : Prop where
  cell_pos : ∀ (n : ℕ) (x : Fin n → E) (j : J), R.opinion n x (cell ⁻¹' {j}) ≠ 0
  smoothing_eq : ∀ (n : ℕ) (x : Fin n → E) (y : E), R.smoothing n (x, y) =
    ENNReal.ofReal c • Measure.dirac y +
      ENNReal.ofReal (1 - c) • (R.opinion n x)[|cell ⁻¹' {cell y}]

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem opinion_ne_zero (R : HarmonicRule E a) (ha : 0 < a) {s : Set E}
    (h0 : R.opinion 0 (Fin.elim0 : Fin 0 → E) s ≠ 0) (n : ℕ) (x : Fin n → E) :
    R.opinion n x s ≠ 0 := by
  induction n with
  | zero => rwa [Subsingleton.elim x Fin.elim0]
  | succ n ih =>
    have h1 : (a + n + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 := R.update n (Fin.init x) (x (Fin.last n))
    rw [Fin.snoc_init_self] at h2
    rw [h2, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine (add_pos_of_pos_of_nonneg (ENNReal.mul_pos ?_ (ih _)) (zero_le)).ne'
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 h1)).ne'

 
theorem smoothsWithinCells_withinCellRule (ha : 0 < a) (q₀ : ProbabilityMeasure E)
    (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h0 : ∀ j, (q₀ : Measure E) (cell ⁻¹' {j}) ≠ 0) :
    SmoothsWithinCells (withinCellRule ha q₀ hcell hc0 hc1) cell c := by
  have h1 (n : ℕ) (x : Fin n → E) (j : J) :
      (withinCellRule ha q₀ hcell hc0 hc1).opinion n x (cell ⁻¹' {j}) ≠ 0 :=
    opinion_ne_zero _ ha (h0 j) n x
  refine ⟨h1, fun n x y => ?_⟩
  change withinCellKernel hcell c (_, y) = _
  rw [withinCellKernel_apply, cellLaw_of_ne_zero cell (h1 n x (cell y))]
  rfl

end WithinCell

end CovarianceLoss.ContinuationLimit
