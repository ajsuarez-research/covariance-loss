import CovarianceLoss.Intervention.GridDensity
import CovarianceLoss.Intervention.SingularTerminal

















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Harmonic

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a)

include ha

 
theorem integral_future_real (n : ℕ) (x : Fin n → E) {S : Set E} (hS : MeasurableSet S) (k : ℕ) :
    ∫ ω, (R.future n k (withStart x k ω)).real S ∂(continuation (R.future n) x) =
      (R.opinion n x).real S := by
  have h (k : ℕ) := (integral_congr_ae (future_real_ae_eq_condExp R ha n x hS k)).trans
    (integral_condExp ((futureFiltration E x).le k))
  rw [h k, ← h 0]
  have h1 (ω : ℕ → E) : (R.future n 0 (withStart x 0 ω)).real S = (R.opinion n x).real S := by
    rw [show withStart x 0 ω = start x from Prod.ext rfl (Subsingleton.elim _ _), R.future_zero]
  simp_rw [h1]
  rw [integral_const, probReal_univ, one_smul]

 
theorem map_draw (n : ℕ) (x : Fin n → E) (k : ℕ) :
    (continuation (R.future n) x).map (fun ω => ω k) = R.opinion n x := by
  have hk : Measurable fun ω : ℕ → E => ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ((continuation (R.future n) x).map fun ω => ω k) :=
    (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
  refine Measure.ext fun S hS => ?_
  rw [← measureReal_eq_measureReal_iff, ← integral_future_real R ha n x hS k,
    ← integral_indicator_one hS, integral_map hk.aemeasurable
      (measurable_one.indicator hS).aestronglyMeasurable]
  have hC (p : History (Fin n → E) E k × E) :
      |(fun p : History (Fin n → E) E k × E => S.indicator (1 : E → ℝ) p.2) p| ≤ 1 := by
    by_cases hp : p.2 ∈ S <;> simp [hp]
  have h1 := RefiningPartition.condExp_continuation R n x k
    (g := fun p : History (Fin n → E) E k × E => S.indicator (1 : E → ℝ) p.2)
    ((measurable_one.indicator hS).comp measurable_snd) hC
  rw [← integral_condExp ((futureFiltration E x).le k), integral_congr_ae h1]
  exact integral_congr_ae (ae_of_all _ fun ω => integral_indicator_one hS)

end Harmonic

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

section Supremum

 
noncomputable def densitySup (a : ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  ⨆ y, 𝒜.density a n x y

omit [IsProbabilityMeasure Q₀] in
 
theorem density_le_of_history (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    𝒜.density a n x y ≤ (a + ∑ i : Fin n, (Q₀.real (𝒜.cell i (x i)))⁻¹) / (a + n) := by
  rw [density]
  gcongr with i _
  by_cases h : 𝒜.index i y = 𝒜.index i (x i)
  · exact (cellDensity_of_eq h).le
  · rw [cellDensity_of_ne h]
    exact inv_nonneg.2 measureReal_nonneg

omit [IsProbabilityMeasure Q₀] in
theorem bddAbove_density (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    BddAbove (Set.range fun y => 𝒜.density a n x y) :=
  ⟨_, Set.forall_mem_range.2 fun y => 𝒜.density_le_of_history ha n x y⟩

omit [IsProbabilityMeasure Q₀] in
 
theorem density_le_densitySup (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    𝒜.density a n x y ≤ 𝒜.densitySup a n x :=
  le_ciSup (𝒜.bddAbove_density ha n x) y

omit [IsProbabilityMeasure Q₀] in
theorem densitySup_nonneg (ha : 0 < a) (n : ℕ) (x : Fin n → E) : 0 ≤ 𝒜.densitySup a n x :=
  Real.iSup_nonneg fun y => (𝒜.density_pos ha n x y).le

 
theorem opinion_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (S : Set E) :
    (𝒜.rule ha).opinion n x S ≤ ENNReal.ofReal (𝒜.densitySup a n x) * Q₀ S := by
  rw [𝒜.opinion_eq_withDensity ha]
  refine (Measure.le_iff'.1 (withDensity_mono (g := fun _ => ENNReal.ofReal (𝒜.densitySup a n x))
    (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (𝒜.density_le_densitySup ha n x y))) S).trans ?_
  rw [withDensity_const, smul_apply, smul_eq_mul]

end Supremum

section Increment

 
theorem integral_integral_eq_toReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure E} [SFinite ν] {F : Ω → E → ℝ} (hF : Measurable (Function.uncurry F))
    (h0 : ∀ ω y, 0 ≤ F ω y) (hfin : ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (F ω y) ∂ν ∂μ ≠ ∞) :
    ∫ ω, ∫ y, F ω y ∂ν ∂μ = (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (F ω y) ∂ν ∂μ).toReal := by
  have h1 (ω : Ω) : ∫ y, F ω y ∂ν = (∫⁻ y, ENNReal.ofReal (F ω y) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => h0 ω y)
      (hF.comp measurable_prodMk_left).aestronglyMeasurable
  have hm : Measurable fun ω => ∫⁻ y, ENNReal.ofReal (F ω y) ∂ν :=
    hF.ennreal_ofReal.lintegral_prod_right'
  simp_rw [h1]
  exact integral_toReal hm.aemeasurable (ae_lt_top hm hfin)

omit [IsProbabilityMeasure Q₀] in
theorem measurable_cellDensity_left (i : ℕ) (y : E) :
    Measurable fun e => cellDensity Q₀ (𝒜.index i) e y :=
  (measurable_cellDensity (𝒜.charges i).measurable).comp (measurable_id.prodMk measurable_const)

omit [IsProbabilityMeasure Q₀] in
theorem abs_cellDensity_sq_le (i : ℕ) (e y : E) :
    |cellDensity Q₀ (𝒜.index i) e y ^ 2| ≤ (Q₀.real (𝒜.cell i y))⁻¹ ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (cellDensity_nonneg _ _) (𝒜.cellDensity_le i e y) 2

omit [IsProbabilityMeasure Q₀] in
 
theorem integral_sq_cellDensity_sub_le_sq (q : Measure E) [IsProbabilityMeasure q] (i : ℕ)
    (y : E) :
    ∫ e, (cellDensity Q₀ (𝒜.index i) e y - q.real (𝒜.cell i y) / Q₀.real (𝒜.cell i y)) ^ 2 ∂q ≤
      ∫ e, cellDensity Q₀ (𝒜.index i) e y ^ 2 ∂q := by
  have hm := 𝒜.measurable_cellDensity_left i y
  have h1 := variance_eq_integral hm.aemeasurable (μ := q)
  rw [𝒜.integral_cellDensity q i y] at h1
  rw [← h1]
  exact variance_le_expectation_sq hm.aestronglyMeasurable

variable [StandardBorelSpace E] [Nonempty E]



theorem integral_sq_step_le_draw (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E) :
    ∫ ω, (𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      (a + (n + k : ℕ) + 1)⁻¹ ^ 2 * ∫ ω, cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2
        ∂(continuation ((𝒜.rule ha).future n) x) := by
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  have hm := 𝒜.measurable_innovation (a := a) n k y
  have hC (p : History (Fin n → E) E k × E) : |𝒜.innovation a n k y p ^ 2| ≤
      ((a + (n + k : ℕ) + 1)⁻¹ * (Q₀.real (𝒜.cell (n + k) y))⁻¹) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (𝒜.abs_innovation_le ha n k y p) 2
  have h1 := condExp_continuation (𝒜.rule ha) n x k (hm.pow_const 2) hC
  have h2 := integral_condExp ((futureFiltration E x).le k) (μ := μ)
    (f := fun ω => 𝒜.innovation a n k y (withStart x k ω, ω k) ^ 2)
  have h3 := condExp_continuation (𝒜.rule ha) n x k
    (g := fun p : History (Fin n → E) E k × E => cellDensity Q₀ (𝒜.index (n + k)) p.2 y ^ 2)
    (((𝒜.measurable_cellDensity_left (n + k) y).comp measurable_snd).pow_const 2)
    fun p => 𝒜.abs_cellDensity_sq_le (n + k) p.2 y
  have h4 := integral_condExp ((futureFiltration E x).le k) (μ := μ)
    (f := fun ω => cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2)
  simp_rw [𝒜.pathDensity_step ha]
  rw [← h2, integral_congr_ae h1, ← h4, integral_congr_ae h3, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun e => sq_nonneg _)
    ((integrable_condExp.congr h3).const_mul _) (ae_of_all _ fun ω => ?_)
  have h5 := 𝒜.density_eq_div ha (n + k) (Fin.append (withStart x k ω).1 (withStart x k ω).2) y
  have h6 := 𝒜.integral_sq_cellDensity_sub_le_sq ((𝒜.rule ha).future n k (withStart x k ω))
    (n + k) y
  have h7 : ((𝒜.rule ha).future n k (withStart x k ω)).real (𝒜.cell (n + k) y) /
      Q₀.real (𝒜.cell (n + k) y) =
        𝒜.density a (n + k) (Fin.append (withStart x k ω).1 (withStart x k ω).2) y := h5.symm
  rw [h7] at h6
  simp only [innovation, mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h6 (sq_nonneg _)

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
theorem measurable_sq_step (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Measurable (Function.uncurry fun (ω : ℕ → E) (y : E) =>
      (𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2) :=
  ((𝒜.measurable_pathDensity n x (k + 1)).sub (𝒜.measurable_pathDensity n x k)).pow_const 2

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
theorem measurable_sq_cellDensity_draw (i k : ℕ) :
    Measurable (Function.uncurry fun (ω : ℕ → E) (y : E) =>
      cellDensity Q₀ (𝒜.index i) (ω k) y ^ 2) :=
  ((measurable_cellDensity (𝒜.charges i).measurable).comp
    (g := fun p : E × E => cellDensity Q₀ (𝒜.index i) p.1 p.2)
    (f := fun p : (ℕ → E) × E => (p.1 k, p.2))
    (((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd)).pow_const 2

 
theorem lintegral_sq_step_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (D : Set E) :
    ∫⁻ ω, ∫⁻ y in D, ENNReal.ofReal
        ((𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2) ∂Q₀
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2) *
        ∫⁻ ω, ∫⁻ y in D, ENNReal.ofReal (cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2) ∂Q₀
          ∂(continuation ((𝒜.rule ha).future n) x) := by
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  have hm1 := (𝒜.measurable_sq_step (a := a) n x k).ennreal_ofReal
  have hm2 := (𝒜.measurable_sq_cellDensity_draw (n + k) k).ennreal_ofReal
  have e1 := lintegral_lintegral_swap (μ := μ) (ν := Q₀.restrict D) (f := fun ω y =>
    ENNReal.ofReal ((𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2))
      hm1.aemeasurable
  have e2 := lintegral_lintegral_swap (μ := μ) (ν := Q₀.restrict D) (f := fun ω y =>
    ENNReal.ofReal (cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2)) hm2.aemeasurable
  rw [e1, e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hi1 : Integrable (fun ω => (𝒜.pathDensity a n x (k + 1) ω y -
      𝒜.pathDensity a n x k ω y) ^ 2) μ :=
    ((𝒜.memLp_pathDensity ha n x (k + 1) y 2 μ).sub
      (𝒜.memLp_pathDensity ha n x k y 2 μ)).integrable_sq
  have hi2 : Integrable (fun ω => cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2) μ :=
    Integrable.of_bound ((𝒜.measurable_cellDensity_left (n + k) y).comp
      (measurable_pi_apply k) |>.pow_const 2).aestronglyMeasurable _
      (ae_of_all _ fun ω => 𝒜.abs_cellDensity_sq_le (n + k) (ω k) y)
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun ω => sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (𝒜.integral_sq_step_le_draw ha n x k y)

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem lintegral_sq_cellDensity (i : ℕ) (e : E) (D : Set E) :
    ∫⁻ y in D, ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) e y ^ 2) ∂Q₀ =
      Q₀ (𝒜.cell i e ∩ D) / Q₀ (𝒜.cell i e) ^ 2 := by
  have hA : MeasurableSet (𝒜.cell i e) := (𝒜.charges i).measurableSet_cell _
  have h1 (y : E) : ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) e y ^ 2) =
      (𝒜.cell i e).indicator (fun _ => (Q₀ (𝒜.cell i e) ^ 2)⁻¹) y := by
    by_cases hy : 𝒜.index i y = 𝒜.index i e
    · rw [cellDensity_of_eq hy, Set.indicator_of_mem (show y ∈ 𝒜.cell i e from hy)]
      change ENNReal.ofReal ((Q₀.real (𝒜.cell i e))⁻¹ ^ 2) = _
      rw [inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos (𝒜.cell_real_pos i e) 2),
        ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
    · rw [cellDensity_of_ne hy, Set.indicator_of_notMem (show y ∉ 𝒜.cell i e from hy)]
      simp
  simp_rw [h1]
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_restrict hA,
    Measure.restrict_apply_univ, mul_comm, div_eq_mul_inv]

omit [StandardBorelSpace E] [Nonempty E] in


theorem lintegral_sq_cellDensity_eq_sum (q : Measure E) (i : ℕ) {D : Set E} {t : Finset J}
    (ht : ∀ y ∈ D, 𝒜.index i y ∈ t) :
    ∫⁻ e, ∫⁻ y in D, ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) e y ^ 2) ∂Q₀ ∂q =
      ∑ j ∈ t, q (𝒜.index i ⁻¹' {j}) * Q₀ (𝒜.index i ⁻¹' {j} ∩ D) /
        Q₀ (𝒜.index i ⁻¹' {j}) ^ 2 := by
  have h1 := setLIntegral_comp_cell (Q₀ := q) (𝒜.charges i).measurable
    (fun j => Q₀ (𝒜.index i ⁻¹' {j} ∩ D) / Q₀ (𝒜.index i ⁻¹' {j}) ^ 2) Set.univ
  rw [Measure.restrict_univ] at h1
  simp_rw [𝒜.lintegral_sq_cellDensity]
  refine h1.trans ?_
  rw [tsum_eq_sum (s := t) fun j hj => ?_]
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← mul_div_assoc]
  · have h2 : 𝒜.index i ⁻¹' {j} ∩ D = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hj ?_
      rw [← show 𝒜.index i y = j from hy.1]
      exact ht y hy.2
    rw [h2, measure_empty, ENNReal.zero_div, zero_mul]

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
 
theorem sum_cells_le {q : Measure E} {M : ℝ≥0∞} (hq : ∀ S, q S ≤ M * Q₀ S) (i : ℕ) (D : Set E)
    (t : Finset J) :
    ∑ j ∈ t, q (𝒜.index i ⁻¹' {j}) * Q₀ (𝒜.index i ⁻¹' {j} ∩ D) / Q₀ (𝒜.index i ⁻¹' {j}) ^ 2 ≤
      M * t.card := by
  rw [mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul t _ M fun j _ => ?_
  calc q (𝒜.index i ⁻¹' {j}) * Q₀ (𝒜.index i ⁻¹' {j} ∩ D) / Q₀ (𝒜.index i ⁻¹' {j}) ^ 2
      ≤ M * Q₀ (𝒜.index i ⁻¹' {j}) * Q₀ (𝒜.index i ⁻¹' {j}) / Q₀ (𝒜.index i ⁻¹' {j}) ^ 2 :=
        ENNReal.div_le_div_right (mul_le_mul' (hq _) (measure_mono Set.inter_subset_left)) _
    _ = M * (Q₀ (𝒜.index i ⁻¹' {j}) ^ 2 / Q₀ (𝒜.index i ⁻¹' {j}) ^ 2) := by
        rw [mul_assoc, ← sq, mul_div_assoc]
    _ ≤ M := mul_le_of_le_one_right' ENNReal.div_self_le_one

 
theorem lintegral_sq_draw_eq (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k i : ℕ) (D : Set E) :
    ∫⁻ ω, ∫⁻ y in D, ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) (ω k) y ^ 2) ∂Q₀
        ∂(continuation ((𝒜.rule ha).future n) x) =
      ∫⁻ e, ∫⁻ y in D, ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) e y ^ 2) ∂Q₀
        ∂((𝒜.rule ha).opinion n x) := by
  have hm : Measurable fun e => ∫⁻ y in D, ENNReal.ofReal
      (cellDensity Q₀ (𝒜.index i) e y ^ 2) ∂Q₀ :=
    ((measurable_cellDensity (𝒜.charges i).measurable).pow_const 2).ennreal_ofReal
      |>.lintegral_prod_right'
  rw [← map_draw (𝒜.rule ha) ha n x k, lintegral_map hm (measurable_pi_apply k)]



theorem lintegral_sq_step_le_card (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) {D : Set E}
    {t : Finset J} (ht : ∀ y ∈ D, 𝒜.index (n + k) y ∈ t) :
    ∫⁻ ω, ∫⁻ y in D, ENNReal.ofReal
        ((𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2) ∂Q₀
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2) *
        (ENNReal.ofReal (𝒜.densitySup a n x) * t.card) := by
  refine (𝒜.lintegral_sq_step_le ha n x k D).trans (mul_le_mul_right ?_ _)
  rw [𝒜.lintegral_sq_draw_eq ha, 𝒜.lintegral_sq_cellDensity_eq_sum _ _ ht]
  exact 𝒜.sum_cells_le (𝒜.opinion_le ha n x) _ _ _




theorem local_increment_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) {D : Set E}
    {t : Finset J} (ht : ∀ y ∈ D, 𝒜.index (n + k) y ∈ t) :
    ∫ ω, ∫ y in D, (𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2 ∂Q₀
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      (a + (n + k : ℕ) + 1)⁻¹ ^ 2 *
        ∫ ω, ∫ y in D, cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2 ∂Q₀
          ∂(continuation ((𝒜.rule ha).future n) x) ∧
    ∫ ω, ∫ y in D, cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2 ∂Q₀
        ∂(continuation ((𝒜.rule ha).future n) x) =
      ∑ j ∈ t, ((𝒜.rule ha).opinion n x).real (𝒜.index (n + k) ⁻¹' {j}) *
        Q₀.real (𝒜.index (n + k) ⁻¹' {j} ∩ D) / Q₀.real (𝒜.index (n + k) ⁻¹' {j}) ^ 2 ∧
    ∑ j ∈ t, ((𝒜.rule ha).opinion n x).real (𝒜.index (n + k) ⁻¹' {j}) *
        Q₀.real (𝒜.index (n + k) ⁻¹' {j} ∩ D) / Q₀.real (𝒜.index (n + k) ⁻¹' {j}) ^ 2 ≤
      𝒜.densitySup a n x * t.card := by
  have hs := 𝒜.sum_cells_le (𝒜.opinion_le ha n x) (n + k) D t
  have he := (𝒜.lintegral_sq_draw_eq ha n x k (n + k) D).trans
    (𝒜.lintegral_sq_cellDensity_eq_sum _ _ ht)
  have hM : ENNReal.ofReal (𝒜.densitySup a n x) * t.card ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have hf2 := ne_top_of_le_ne_top hM (he.trans_le hs)
  have hf1 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2)
    (𝒜.lintegral_sq_step_le ha n x k D)
  have e1 := integral_integral_eq_toReal (𝒜.measurable_sq_step (a := a) n x k)
    (fun _ _ => sq_nonneg _) hf1
  have e2 := integral_integral_eq_toReal (𝒜.measurable_sq_cellDensity_draw (n + k) k)
    (fun _ _ => sq_nonneg _) hf2
  have e3 : (∑ j ∈ t, (𝒜.rule ha).opinion n x (𝒜.index (n + k) ⁻¹' {j}) *
      Q₀ (𝒜.index (n + k) ⁻¹' {j} ∩ D) / Q₀ (𝒜.index (n + k) ⁻¹' {j}) ^ 2).toReal =
        ∑ j ∈ t, ((𝒜.rule ha).opinion n x).real (𝒜.index (n + k) ⁻¹' {j}) *
          Q₀.real (𝒜.index (n + k) ⁻¹' {j} ∩ D) / Q₀.real (𝒜.index (n + k) ⁻¹' {j}) ^ 2 := by
    rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top (ne_top_of_le_ne_top hM hs)
      (single_le_sum (f := fun j => (𝒜.rule ha).opinion n x (𝒜.index (n + k) ⁻¹' {j}) *
        Q₀ (𝒜.index (n + k) ⁻¹' {j} ∩ D) / Q₀ (𝒜.index (n + k) ⁻¹' {j}) ^ 2)
        (fun _ _ => zero_le) hj)]
    refine sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2)
      (𝒜.lintegral_sq_step_le ha n x k D)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  · rw [e2, he, e3]
  · have h := ENNReal.toReal_mono hM hs
    rwa [e3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (𝒜.densitySup_nonneg ha n x),
      ENNReal.toReal_natCast] at h

end Increment

end RefiningPartition

section Grid

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a K : ℝ}

 
noncomputable def meetingCells (j : ℕ) (K : ℝ) : Finset ℤ :=
  Finset.Icc (dyadicIndex j (-K)) (dyadicIndex j K)

theorem monotone_dyadicIndex (j : ℕ) : Monotone (dyadicIndex j) := fun _ _ h =>
  Int.floor_le_floor (mul_le_mul_of_nonneg_left h (by positivity))

theorem mem_meetingCells_of_mem (j : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-K) K) :
    dyadicIndex j y ∈ meetingCells j K :=
  Finset.mem_Icc.2 ⟨monotone_dyadicIndex j hy.1, monotone_dyadicIndex j hy.2⟩

 
theorem mem_meetingCells_iff (hK : 0 ≤ K) (j : ℕ) (k : ℤ) :
    k ∈ meetingCells j K ↔ (dyadicIndex j ⁻¹' {k} ∩ Set.Icc (-K) K).Nonempty := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 h
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    rcases h1.eq_or_lt with h3 | h3
    · exact ⟨-K, h3, le_rfl, by linarith⟩
    · have h4 : (2 : ℝ) ^ j * -K < k := by
        have h5 := Int.lt_floor_add_one ((2 : ℝ) ^ j * -K)
        have h6 : (dyadicIndex j (-K) : ℝ) + 1 ≤ k := by exact_mod_cast h3
        exact h5.trans_le h6
      have h7 : (k : ℝ) ≤ 2 ^ j * K := (Int.cast_le.2 h2).trans (Int.floor_le _)
      refine ⟨k / 2 ^ j, ?_, ?_, ?_⟩
      · rw [Set.mem_preimage, Set.mem_singleton_iff, dyadicIndex, mul_div_cancel₀ _ hp.ne',
          Int.floor_intCast]
      · rw [le_div_iff₀ hp]
        linarith
      · rw [div_le_iff₀ hp]
        linarith
  · rintro ⟨y, hy, hy'⟩
    rw [← show dyadicIndex j y = k from hy]
    exact mem_meetingCells_of_mem j hy'

 
theorem card_meetingCells_le (hK : 0 ≤ K) (j : ℕ) :
    ((meetingCells j K).card : ℝ) ≤ 2 * K / (2 ^ j)⁻¹ + 2 := by
  have h1 : dyadicIndex j (-K) ≤ dyadicIndex j K + 1 :=
    (monotone_dyadicIndex j (by linarith)).trans (by linarith)
  have h2 : ((meetingCells j K).card : ℝ) = dyadicIndex j K + 1 - dyadicIndex j (-K) := by
    rw [meetingCells, Int.card_Icc]
    have h3 : (((dyadicIndex j K + 1 - dyadicIndex j (-K)).toNat : ℤ) : ℝ) =
        ((dyadicIndex j K + 1 - dyadicIndex j (-K) : ℤ) : ℝ) :=
      congrArg _ (Int.toNat_of_nonneg (by linarith))
    push_cast at h3
    exact h3
  have h4 : (dyadicIndex j K : ℝ) ≤ 2 ^ j * K := Int.floor_le _
  have h5 : (2 : ℝ) ^ j * -K < dyadicIndex j (-K) + 1 := Int.lt_floor_add_one _
  rw [h2, div_inv_eq_mul]
  linarith



theorem grid_local_increment_le (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J) (hK : 0 ≤ K)
    (n : ℕ) (x : Fin n → ℝ) (k : ℕ) :
    let 𝒜 := dyadicGrid hQ hJ
    let μ := continuation ((𝒜.rule ha).future n) x
    let D := Set.Icc (-K) K
    let 𝒞 := meetingCells (J (n + k)) K
    ∫ ω, ∫ y in D, (𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2 ∂Q₀ ∂μ ≤
        (a + (n + k : ℕ) + 1)⁻¹ ^ 2 *
          ∫ ω, ∫ y in D, cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2 ∂Q₀ ∂μ ∧
      ∫ ω, ∫ y in D, cellDensity Q₀ (𝒜.index (n + k)) (ω k) y ^ 2 ∂Q₀ ∂μ =
        ∑ j ∈ 𝒞, ((𝒜.rule ha).opinion n x).real (𝒜.index (n + k) ⁻¹' {j}) *
          Q₀.real (𝒜.index (n + k) ⁻¹' {j} ∩ D) / Q₀.real (𝒜.index (n + k) ⁻¹' {j}) ^ 2 ∧
      ∑ j ∈ 𝒞, ((𝒜.rule ha).opinion n x).real (𝒜.index (n + k) ⁻¹' {j}) *
          Q₀.real (𝒜.index (n + k) ⁻¹' {j} ∩ D) / Q₀.real (𝒜.index (n + k) ⁻¹' {j}) ^ 2 ≤
        𝒜.densitySup a n x * 𝒞.card ∧
      (𝒞.card : ℝ) ≤ 2 * K / cellWidth J (n + k) + 2 := by
  intro 𝒜 μ D 𝒞
  have h := 𝒜.local_increment_le ha n x k (D := D) (t := 𝒞)
    fun y hy => mem_meetingCells_of_mem (J (n + k)) hy
  exact ⟨h.1, h.2.1, h.2.2, card_meetingCells_le hK _⟩

end Grid

end CovarianceLoss.Intervention
