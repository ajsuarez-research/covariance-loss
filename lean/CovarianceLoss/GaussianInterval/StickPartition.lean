import CovarianceLoss.AffineLaw
import CovarianceLoss.GaussianInterval.DirichletConjugacy











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet
open scoped ENNReal

 
theorem mixes_unique {s : ℝ} (hs : 0 < s) {m m' b : ℕ → ℝ} (hm : Mixes s m b m)
    (hm' : Mixes s m' b m') (h0 : m 0 = m' 0) (hb : b 0 = 1) : m = m' := by
  refine momentSeries_injective hs (weighted_derivative_unique ?_ ?_
    (momentSeries_equation hs hm) (momentSeries_equation hs hm'))
  · rw [momentSeries_coeff_zero, momentSeries_coeff_zero, h0]
  · rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_mk, hb, PowerSeries.coeff_zero_one,
      sub_self, mul_zero]

section Partition

variable {J : Type*} [Fintype J] {α : J → ℝ}

theorem abs_apply_le_of_abs_le (L : StrongDual ℝ (J → ℝ)) {w : J → ℝ} (hw : ∀ j, |w j| ≤ 1) :
    ‖L w‖ ≤ ‖L‖ :=
  (L.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg L)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 hw))

theorem integrable_pow_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (L : StrongDual ℝ (J → ℝ)) (n : ℕ) :
    Integrable (fun w => L w ^ n) (gammaNormalizedLaw α) := by
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  refine Integrable.of_bound (L.continuous.measurable.pow_const n).aestronglyMeasurable (‖L‖ ^ n) ?_
  filter_upwards [ae_abs_gammaNormalizedLaw_le hα] with w hw
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (abs_apply_le_of_abs_le L hw) n

variable [DecidableEq J]

 
theorem gammaNormalizedLaw_mixes (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    (L : StrongDual ℝ (J → ℝ)) :
    Mixes (∑ j, α j) (fun n => ∫ w, L w ^ n ∂(gammaNormalizedLaw α))
      (fun n => ∑ j, α j / (∑ i, α i) * L (Pi.single j 1) ^ n)
      (fun n => ∫ w, L w ^ n ∂(gammaNormalizedLaw α)) := by
  intro n
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have := isProbabilityMeasureBeta hs one_pos
  have hm : Measurable fun w : J → ℝ => L w ^ n := L.continuous.measurable.pow_const n
  have h1 (j : J) : ∫ w, L w ^ n ∂(gammaNormalizedLaw (α + Pi.single j 1)) =
      ∑ i ∈ Finset.range (n + 1), mixCoeff (∑ i, α i) n i *
        (∫ w, L w ^ i ∂(gammaNormalizedLaw α)) * L (Pi.single j 1) ^ (n - i) := by
    have h2 := gammaNormalizedLaw_add_single hα hs j
    have h3 : Measurable fun p : ℝ × (J → ℝ) =>
        p.1 • p.2 + (1 - p.1) • (Pi.single j 1 : J → ℝ) := by fun_prop
    have h4 : Integrable (fun p : ℝ × (J → ℝ) =>
        L (p.1 • p.2 + (1 - p.1) • (Pi.single j 1 : J → ℝ)) ^ n)
        ((betaMeasure (∑ i, α i) 1).prod (gammaNormalizedLaw α)) := by
      have h5 := integrable_pow_gammaNormalizedLaw (add_single_nonneg hα j) L n
      rw [← h2, integrable_map_measure hm.aestronglyMeasurable h3.aemeasurable] at h5
      exact h5
    rw [← h2, integral_map h3.aemeasurable hm.aestronglyMeasurable, integral_prod_symm _ h4]
    have h5 (w : J → ℝ) : ∫ t, L (t • w + (1 - t) • (Pi.single j 1 : J → ℝ)) ^ n
        ∂(betaMeasure (∑ i, α i) 1) = ∑ i ∈ Finset.range (n + 1),
          mixCoeff (∑ i, α i) n i * L w ^ i * L (Pi.single j 1) ^ (n - i) := by
      rw [← mixMoment_sum hs, mixMoment]
      simp only [map_add, map_smul, smul_eq_mul]
    simp only [h5]
    rw [integral_finsetSum _ fun i _ =>
      ((integrable_pow_gammaNormalizedLaw hα L i).const_mul _).mul_const _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const, integral_const_mul]
  have h6 (j : J) : Integrable (fun w => L w ^ n)
      (ENNReal.ofReal (α j / ∑ i, α i) • gammaNormalizedLaw (α + Pi.single j 1)) :=
    (integrable_pow_gammaNormalizedLaw (add_single_nonneg hα j) L n).smul_measure
      ENNReal.ofReal_ne_top
  have h7 : ∫ w, L w ^ n ∂(gammaNormalizedLaw α) = ∑ j, α j / (∑ i, α i) *
      ∫ w, L w ^ n ∂(gammaNormalizedLaw (α + Pi.single j 1)) := by
    conv_lhs => rw [gammaNormalizedLaw_eq_sum hα hs]
    rw [integral_finsetSum_measure fun j _ => h6 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (hα j) hs.le), smul_eq_mul]
  dsimp only
  rw [h7]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Partition

variable {E : Type*} [MeasurableSpace E] {J : Type*} [MeasurableSpace J]
  [MeasurableSingletonClass J]

 
noncomputable def cellVector (c : E → J) (p : ProbabilityMeasure E) (j : J) : ℝ :=
  cell (c ⁻¹' {j}) p

theorem measurable_cellVector {c : E → J} (hc : Measurable c) : Measurable (cellVector c) :=
  measurable_pi_iff.2 fun j => measurable_cell (hc (measurableSet_singleton j))

variable [Fintype J]



theorem map_cellVector_stickLaw {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {c : E → J} (hc : Measurable c) : (stickLaw s hs q).map (cellVector c) =
      gammaNormalizedLaw fun j => s * q.real (c ⁻¹' {j}) := by
  classical
  set α : J → ℝ := fun j => s * q.real (c ⁻¹' {j}) with hαdef
  have hα (j : J) : 0 ≤ α j := mul_nonneg hs.le measureReal_nonneg
  have hsum : ∑ j, α j = s := sum_scaled_weight hc q s
  have hpos : 0 < ∑ j, α j := by rwa [hsum]
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have hm := measurable_cellVector hc
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  refine congrArg (fun ρ => charFun ρ 1) ?_
  have hL : Measurable L := L.continuous.measurable
  have hf : AffineTest (fun p => L (cellVector c p)) ‖L‖ :=
    affineTest_cells (fun j => c ⁻¹' {j}) (fun j => hc (measurableSet_singleton j)) L
  have h1 := hf.stickLaw_mixes hs q
  have h2 := gammaNormalizedLaw_mixes hα hpos L
  rw [hsum] at h2
  have h3 : (fun n => moment ((fun p => L (cellVector c p)) ∘ atom) n q) =
      fun n => ∑ j, α j / s * L (Pi.single j 1) ^ n := by
    funext n
    have h4 (x : E) : cellVector c (atom x) = Pi.single (c x) 1 := by
      funext j
      rw [cellVector, cell_atom (hc (measurableSet_singleton j))]
      by_cases h : j = c x
      · subst h
        rw [Pi.single_eq_same, indicator_of_mem (show x ∈ c ⁻¹' {c x} from rfl), Pi.one_apply]
      · rw [Pi.single_eq_of_ne h, indicator_of_notMem
          (show x ∉ c ⁻¹' {j} from fun hx => h (mem_singleton_iff.1 hx).symm)]
    change ∫ x, L (cellVector c (atom x)) ^ n ∂q = _
    simp only [h4]
    rw [integral_comp_cell q hc fun j => L (Pi.single j 1) ^ n]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hαdef, mul_div_cancel_left₀ _ hs.ne']
  rw [h3] at h1
  have h5 := mixes_unique hs h1 h2 (by simp [moment]) (by
    simp only [pow_zero, mul_one]
    rw [← Finset.sum_div, hsum, div_self hs.ne'])
  have hbound : ∀ᵐ y ∂((stickLaw s hs q).map (cellVector c)).map L, ‖y‖ ≤ ‖L‖ := by
    rw [Measure.map_map hL hm, ae_map_iff (hL.comp hm).aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    exact ae_of_all _ hf.bound
  refine bounded_measure_ext hbound ?_ fun n => ?_
  · rw [ae_map_iff hL.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    filter_upwards [ae_abs_gammaNormalizedLaw_le hα] with w hw
    exact abs_apply_le_of_abs_le L hw
  · have hn : Measurable fun y : ℝ => y ^ n := by fun_prop
    rw [Measure.map_map hL hm, integral_map (hL.comp hm).aemeasurable hn.aestronglyMeasurable,
      integral_map hL.aemeasurable hn.aestronglyMeasurable]
    exact congrFun h5 n

theorem measurable_decide_mem {I : Type*} {A : I → Set E} [∀ i, DecidablePred (· ∈ A i)]
    (hA : ∀ i, MeasurableSet (A i)) : Measurable fun (x : E) (i : I) => decide (x ∈ A i) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h : (fun x => decide (x ∈ A i)) ⁻¹' {true} = A i := by
    ext x
    exact decide_eq_true_iff
  rw [h]
  exact hA i

 
theorem cell_eq_sum_cellVector {I : Type*} [Fintype I] [DecidableEq I] {A : I → Set E}
    [∀ i, DecidablePred (· ∈ A i)] (hA : ∀ i, MeasurableSet (A i)) (p : ProbabilityMeasure E)
    (i : I) : cell (A i) p = ∑ j : I → Bool, cellVector (fun x i => decide (x ∈ A i)) p j *
      if j i then 1 else 0 := by
  have h1 := integral_comp_cell (p : Measure E) (measurable_decide_mem hA)
    fun j : I → Bool => if j i then (1 : ℝ) else 0
  have h2 : (fun x => if decide (x ∈ A i) then (1 : ℝ) else 0) = (A i).indicator 1 := by
    funext x
    by_cases hx : x ∈ A i <;> simp [hx]
  rw [h2, integral_indicator_one (hA i)] at h1
  exact h1

 
theorem law_eq_of_partitions [StandardBorelSpace E] [Nonempty E]
    {μ ν : Measure (ProbabilityMeasure E)} [IsFiniteMeasure μ]
    (h : ∀ (I : Finset ℚ) (c : E → I → Bool), Measurable c →
      μ.map (cellVector c) = ν.map (cellVector c)) : μ = ν := by
  classical
  refine law_eq_of_finite_cells fun I A hA => ?_
  have hc := measurable_decide_mem hA
  have h1 : (fun (p : ProbabilityMeasure E) (i : I) => cell (A i) p) =
      (fun (w : (I → Bool) → ℝ) (i : I) => ∑ j : I → Bool, w j * if j i then 1 else 0) ∘
        cellVector fun (x : E) (i : I) => decide (x ∈ A i) :=
    funext fun p => funext fun i => cell_eq_sum_cellVector hA p i
  rw [h1, ← Measure.map_map (by fun_prop) (measurable_cellVector hc),
    ← Measure.map_map (by fun_prop) (measurable_cellVector hc), h I _ hc]

end CovarianceLoss.GaussianInterval
