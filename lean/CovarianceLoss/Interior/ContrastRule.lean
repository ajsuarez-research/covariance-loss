import CovarianceLoss.Interior.PathSteps
import CovarianceLoss.Interior.SwitchRule
import CovarianceLoss.Interior.TestSchedule












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

section Kernel

 
noncomputable def splitShare (q : Measure (Fin 3)) : ℝ := q.real {1} / (q.real {1} + q.real {2})

theorem splitShare_mem (q : Measure (Fin 3)) : splitShare q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg measureReal_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg),
    div_le_one_of_le₀ (le_add_of_nonneg_right measureReal_nonneg)
      (add_nonneg measureReal_nonneg measureReal_nonneg)⟩

 
noncomputable def blockLaw (q : Measure (Fin 3)) : Measure (Fin 3) :=
  ENNReal.ofReal (splitShare q) • Measure.dirac 1 +
    ENNReal.ofReal (1 - splitShare q) • Measure.dirac 2



noncomputable def blockKernel (q : Measure (Fin 3)) : Kernel (Fin 3) (Fin 3) where
  toFun y := if y = 0 then Measure.dirac 0 else blockLaw q
  measurable' := measurable_of_countable _

variable (q : Measure (Fin 3))

theorem blockKernel_zero : blockKernel q 0 = Measure.dirac 0 := by
  change (if (0 : Fin 3) = 0 then Measure.dirac 0 else blockLaw q) = _
  exact ite_eq_left rfl

theorem blockKernel_of_ne {y : Fin 3} (hy : y ≠ 0) : blockKernel q y = blockLaw q :=
  ite_eq_right hy

theorem ofReal_splitShare_add :
    ENNReal.ofReal (splitShare q) + ENNReal.ofReal (1 - splitShare q) = 1 := by
  obtain ⟨h0, h1⟩ := splitShare_mem q
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

instance isProbabilityMeasure_blockLaw : IsProbabilityMeasure (blockLaw q) := by
  refine ⟨?_⟩
  rw [blockLaw, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ofReal_splitShare_add]

instance isMarkovKernel_blockKernel : IsMarkovKernel (blockKernel q) := by
  refine ⟨fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy, blockKernel_zero]
    infer_instance
  · rw [blockKernel_of_ne q hy]
    infer_instance

theorem integral_blockLaw (φ : Fin 3 → ℝ) :
    ∫ y, φ y ∂(blockLaw q) = splitShare q * φ 1 + (1 - splitShare q) * φ 2 := by
  obtain ⟨h0, h1⟩ := splitShare_mem q
  rw [blockLaw, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

 
theorem comp_blockKernel_self (y : Fin 3) : blockKernel q ∘ₘ blockKernel q y = blockKernel q y := by
  by_cases hy : y = 0
  · rw [hy, blockKernel_zero, Measure.dirac_bind (Kernel.measurable _), blockKernel_zero]
  · rw [blockKernel_of_ne q hy]
    nth_rewrite 1 [blockLaw]
    rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
      Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _),
      blockKernel_of_ne q (by decide), blockKernel_of_ne q (by decide), ← add_smul,
      ofReal_splitShare_add, one_smul]

 
theorem comp_blockKernel [IsProbabilityMeasure q] (h : 0 < q.real {1} + q.real {2}) :
    blockKernel q ∘ₘ q = q := by
  refine Measure.ext_of_measureReal_singleton fun j => ?_
  have h1 : (blockKernel q ∘ₘ q).real {j} = ∑ y, q.real {y} * (blockKernel q y).real {j} := by
    rw [measureReal_def, Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _),
      lintegral_fintype, ENNReal.toReal_sum fun y _ =>
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact sum_congr rfl fun y _ => by rw [ENNReal.toReal_mul, mul_comm]; rfl
  have h2 (y : Fin 3) (hy : y ≠ 0) : (blockKernel q y).real {j} =
      splitShare q * (if j = 1 then 1 else 0) + (1 - splitShare q) * (if j = 2 then 1 else 0) := by
    rw [blockKernel_of_ne q hy, ← integral_indicator_one (measurableSet_singleton j),
      integral_blockLaw]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, eq_comm (b := j)]
  have h3 : (blockKernel q 0).real {j} = if j = 0 then 1 else 0 := by
    rw [blockKernel_zero, ← integral_indicator_one (measurableSet_singleton j), integral_dirac]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, eq_comm (b := j)]
  have h4 : splitShare q * (q.real {1} + q.real {2}) = q.real {1} := div_mul_cancel₀ _ h.ne'
  rw [h1, Fin.sum_univ_three, h3, h2 1 (by decide), h2 2 (by decide)]
  fin_cases j
  · simp
  · simp
    linarith
  · simp
    linarith

end Kernel

section Rule

 
def refreshSet (π : ℝ) (m i : ℕ) : Set (Fin i → Fin 3) :=
  {x | TestRefreshes π m i (joinedPath x fun _ => 0)}

theorem samplePrefix_mem_refreshSet {π : ℝ} {m i : ℕ} {ω : ℕ → Fin 3} :
    samplePrefix i ω ∈ refreshSet π m i ↔ TestRefreshes π m i ω :=
  (dependsOn_testRefreshes π m i fun j hj => by
    simp [joinedPath, samplePrefix, mem_range.1 (mem_coe.1 hj)]).to_iff

variable {a : ℝ} (ha : 0 ≤ a) (q₀ : Measure (Fin 3)) [IsProbabilityMeasure q₀]
  (hq₀ : 0 < q₀.real {1} + q₀.real {2}) (m : ℕ)



noncomputable def contrastRule : HarmonicRule (Fin 3) a :=
  switchRule (S := refreshSet (splitShare q₀) m) (fun _ => (Set.to_countable _).measurableSet)
    (comp_blockKernel q₀ hq₀) (comp_blockKernel_self q₀) ha

theorem contrastRule_opinion_zero (x : Fin 0 → Fin 3) :
    (contrastRule ha q₀ hq₀ m).opinion 0 x = q₀ :=
  rfl

 
theorem contrastRule_smoothing_of_refreshes {i : ℕ} {ω : ℕ → Fin 3}
    (h : TestRefreshes (splitShare q₀) m i ω) (y : Fin 3) :
    (contrastRule ha q₀ hq₀ m).smoothing i (samplePrefix i ω, y) =
      (contrastRule ha q₀ hq₀ m).opinion i (samplePrefix i ω) :=
  switchRule_smoothing_of_mem _ _ _ _ (samplePrefix_mem_refreshSet.2 h) y

 
theorem contrastRule_smoothing_of_not_refreshes {i : ℕ} {ω : ℕ → Fin 3}
    (h : ¬ TestRefreshes (splitShare q₀) m i ω) (y : Fin 3) :
    (contrastRule ha q₀ hq₀ m).smoothing i (samplePrefix i ω, y) = blockKernel q₀ y :=
  switchRule_smoothing_of_notMem _ _ _ _ (mt samplePrefix_mem_refreshSet.1 h) y

 
theorem measureReal_three (μ : Measure (Fin 3)) [IsProbabilityMeasure μ] :
    μ.real {0} + μ.real {1} + μ.real {2} = 1 := by
  have h := integral_fintype (μ := μ) (f := fun _ : Fin 3 => (1 : ℝ)) .of_finite
  rw [integral_const, probReal_univ, one_smul, Fin.sum_univ_three] at h
  simpa using h.symm

omit [IsProbabilityMeasure q₀] in
 
theorem integral_splitScore_blockKernel (y : Fin 3) :
    ∫ z, splitScore (splitShare q₀) z ∂(blockKernel q₀ y) = 0 := by
  by_cases hy : y = 0
  · rw [hy, blockKernel_zero, integral_dirac]
    simp [splitScore]
  · rw [blockKernel_of_ne q₀ hy, integral_blockLaw]
    simp [splitScore]
    ring

 
theorem integral_splitScore_opinion (n : ℕ) (x : Fin n → Fin 3) :
    ∫ y, splitScore (splitShare q₀) y ∂((contrastRule ha q₀ hq₀ m).opinion n x) = 0 := by
  have h := invariant_average (comp_switchRule_opinion (S := refreshSet (splitShare q₀) m)
    (fun _ => (Set.to_countable _).measurableSet) (comp_blockKernel q₀ hq₀)
    (comp_blockKernel_self q₀) ha n x) (Φ := splitScore (splitShare q₀)) .of_finite
  simp only [integral_splitScore_blockKernel, integral_zero] at h
  exact h.symm



theorem contrastRule_share (n : ℕ) (x : Fin n → Fin 3) :
    ((contrastRule ha q₀ hq₀ m).opinion n x).real {1} = splitShare q₀ *
      (((contrastRule ha q₀ hq₀ m).opinion n x).real {1} +
        ((contrastRule ha q₀ hq₀ m).opinion n x).real {2}) := by
  have h := integral_splitScore_opinion ha q₀ hq₀ m n x
  rw [integral_splitScore] at h
  linarith

 
theorem contrastRule_two (n : ℕ) (x : Fin n → Fin 3) :
    ((contrastRule ha q₀ hq₀ m).opinion n x).real {1} =
      splitShare q₀ * (1 - ((contrastRule ha q₀ hq₀ m).opinion n x).real {0}) := by
  have h1 := contrastRule_share ha q₀ hq₀ m n x
  have h2 := measureReal_three ((contrastRule ha q₀ hq₀ m).opinion n x)
  rw [← h2]
  convert h1 using 2
  ring

end Rule

section Contrast

 
def firstState (y : Fin 3) : ℝ := if y = 0 then 1 else 0

theorem firstState_mem (y : Fin 3) : firstState y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [firstState]
  split_ifs <;> norm_num

theorem abs_firstState_le (y : Fin 3) : |firstState y| ≤ 1 := by
  obtain ⟨h0, h1⟩ := firstState_mem y
  rwa [abs_of_nonneg h0]

theorem firstState_sq (y : Fin 3) : firstState y ^ 2 = firstState y := by
  rw [firstState]
  split_ifs <;> norm_num

theorem integral_firstState (μ : Measure (Fin 3)) [IsFiniteMeasure μ] :
    ∫ y, firstState y ∂μ = μ.real {0} := by
  rw [integral_fintype .of_finite, Fin.sum_univ_three]
  simp [firstState]

 
theorem integral_firstState_blockKernel (q : Measure (Fin 3)) (y : Fin 3) :
    ∫ z, firstState z ∂(blockKernel q y) = firstState y := by
  by_cases hy : y = 0
  · rw [hy, blockKernel_zero, integral_dirac]
  · rw [blockKernel_of_ne q hy, integral_blockLaw, firstState, firstState, firstState,
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right hy]
    ring

variable {a : ℝ} (ha : 0 ≤ a) (q₀ : Measure (Fin 3)) [IsProbabilityMeasure q₀]
  (hq₀ : 0 < q₀.real {1} + q₀.real {2}) (m : ℕ)

open Classical in


theorem abs_displacement_firstState_le (i : ℕ) (ω : ℕ → Fin 3) (y : Fin 3) :
    |(contrastRule ha q₀ hq₀ m).displacement firstState i (samplePrefix i ω) y| ≤
      if TestRefreshes (splitShare q₀) m i ω then 1 else 0 := by
  rw [HarmonicRule.displacement]
  split_ifs with h
  · rw [contrastRule_smoothing_of_refreshes ha q₀ hq₀ m h, integral_firstState]
    obtain ⟨h0, h1⟩ := firstState_mem y
    have h2 : 0 ≤ ((contrastRule ha q₀ hq₀ m).opinion i (samplePrefix i ω)).real {0} :=
      measureReal_nonneg
    have h3 : ((contrastRule ha q₀ hq₀ m).opinion i (samplePrefix i ω)).real {0} ≤ 1 :=
      measureReal_le_one
    rw [abs_le]
    constructor <;> linarith
  · rw [contrastRule_smoothing_of_not_refreshes ha q₀ hq₀ m h, integral_firstState_blockKernel,
      sub_self, abs_zero]

open Classical in


theorem abs_centering_firstState_le {n : ℕ} (hn : 0 < n) (ω : ℕ → Fin 3) :
    (a + n) * |((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {0} -
        empiricalMean firstState n (samplePrefix n ω)| ≤
      a + #{i ∈ range n | TestRefreshes (splitShare q₀) m i ω} := by
  set R := contrastRule ha q₀ hq₀ m with hR
  have hB (y : Fin 3) : ‖firstState y - 1 / 2‖ ≤ 1 / 2 := by
    obtain ⟨h0, h1⟩ := firstState_mem y
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h1 := norm_centering_le_sum (R := R) ha (Φ := fun y => firstState y - 1 / 2)
    .of_discrete hB hn ω
  have h2 (μ : Measure (Fin 3)) [IsProbabilityMeasure μ] :
      ∫ y, (firstState y - 1 / 2) ∂μ = μ.real {0} - 1 / 2 := by
    rw [integral_sub .of_finite .of_finite, integral_firstState, integral_const, probReal_univ,
      one_smul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h3 : empiricalMean (fun y => firstState y - 1 / 2) n (samplePrefix n ω) =
      empiricalMean firstState n (samplePrefix n ω) - 1 / 2 := by
    rw [empiricalMean, empiricalMean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub]
    field_simp
  have h4 (i : ℕ) : ‖R.displacement (fun y => firstState y - 1 / 2) i (samplePrefix i ω) (ω i)‖ ≤
      if TestRefreshes (splitShare q₀) m i ω then 1 else 0 := by
    refine le_of_eq_of_le ?_ (abs_displacement_firstState_le ha q₀ hq₀ m i ω (ω i))
    rw [HarmonicRule.displacement, HarmonicRule.displacement, h2, integral_firstState,
      Real.norm_eq_abs]
    congr 1
    ring
  rw [h2, h3, Real.norm_eq_abs, sub_sub_sub_cancel_right] at h1
  refine h1.trans (add_le_add (by linarith) ((sum_le_sum fun i _ => h4 i).trans_eq ?_))
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

end Contrast

end CovarianceLoss.Interior
