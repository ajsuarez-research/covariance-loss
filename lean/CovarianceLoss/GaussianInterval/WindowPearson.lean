import CovarianceLoss.GaussianInterval.ProjectedGaussian
import CovarianceLoss.GaussianInterval.WindowMean










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.Interior
open HarmonicRule (cellCount)
open StatLean.MultipleTesting (chiSquared isProbabilityMeasure_chiSquared)
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section Cells

variable {E : Type u} [MeasurableSpace E] {J : ℕ}



noncomputable def pearson (P : Measure E) (c : E → Fin (J + 1)) {n : ℕ} (x : Fin n → E) : ℝ :=
  n * ∑ j, (cellCount c x j / n - P.real (c ⁻¹' {j})) ^ 2 / P.real (c ⁻¹' {j})

 
noncomputable def normalizedCells (P : Measure E) (c : E → Fin (J + 1)) {n : ℕ} (x : Fin n → E) :
    EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 fun j => √n * (cellCount c x j / n - P.real (c ⁻¹' {j})) / √(P.real (c ⁻¹' {j}))

 
noncomputable def rootWeights (P : Measure E) (c : E → Fin (J + 1)) :
    EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 fun j => √(P.real (c ⁻¹' {j}))

 
noncomputable def cellTest (P : Measure E) (c : E → Fin (J + 1))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (y : E) : ℝ :=
  u (c y) / √(P.real (c ⁻¹' {c y}))

variable (P : Measure E) [IsProbabilityMeasure P] {c : E → Fin (J + 1)}

omit [IsProbabilityMeasure P] in
 
theorem norm_sq_normalizedCells {n : ℕ} (x : Fin n → E) :
    ‖normalizedCells P c x‖ ^ 2 = pearson P c x := by
  rw [EuclideanSpace.norm_sq_eq, pearson, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [normalizedCells]
  rw [Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt measureReal_nonneg, mul_div_assoc]

omit [IsProbabilityMeasure P] in
theorem measurable_cellTest (hc : Measurable c) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Measurable (cellTest P c u) :=
  (Measurable.of_discrete (f := fun j => u j / √(P.real (c ⁻¹' {j})))).comp hc

omit [IsProbabilityMeasure P] in
theorem abs_cellTest_le (u : EuclideanSpace ℝ (Fin (J + 1))) (y : E) :
    |cellTest P c u y| ≤ ∑ j, |u j / √(P.real (c ⁻¹' {j}))| :=
  Finset.single_le_sum (f := fun j => |u j / √(P.real (c ⁻¹' {j}))|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (c y))

omit [MeasurableSpace E] in
theorem sum_comp_eq_sum_cellCount {n : ℕ} (x : Fin n → E) (c : E → Fin (J + 1))
    (g : Fin (J + 1) → ℝ) : ∑ i, g (c (x i)) = ∑ j, cellCount c x j * g j := by
  rw [← Finset.sum_fiberwise Finset.univ (fun i => c (x i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    nsmul_eq_mul]
  rfl

 
theorem inner_normalizedCells (hc : Measurable c) (u : EuclideanSpace ℝ (Fin (J + 1))) {n : ℕ}
    (x : Fin n → E) : ⟪normalizedCells P c x, u⟫ = samplingError P (cellTest P c u) x := by
  have h1 : ∫ y, cellTest P c u y ∂P =
      ∑ j, P.real (c ⁻¹' {j}) * (u j / √(P.real (c ⁻¹' {j}))) :=
    integral_comp_cell P hc fun j => u j / √(P.real (c ⁻¹' {j}))
  have h2 : ∑ i, cellTest P c u (x i) = ∑ j, cellCount c x j * (u j / √(P.real (c ⁻¹' {j}))) :=
    sum_comp_eq_sum_cellCount x c fun j => u j / √(P.real (c ⁻¹' {j}))
  rw [samplingError, empMean, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [normalizedCells, RCLike.inner_apply, RCLike.conj_to_real]
  ring

theorem PositiveCells.real_pos (hp : PositiveCells P c) (j : Fin (J + 1)) :
    0 < P.real (c ⁻¹' {j}) :=
  ENNReal.toReal_pos (hp.ne_zero j) (measure_ne_top _ _)

theorem norm_rootWeights (hc : Measurable c) : ‖rootWeights P c‖ = 1 := by
  have h1 : ‖rootWeights P c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2 := integral_comp_cell P hc fun _ => (1 : ℝ)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rootWeights]
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt measureReal_nonneg]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

 
theorem variance_cellTest (hp : PositiveCells P c) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Var[cellTest P c u; P] = ‖u‖ ^ 2 - ⟪rootWeights P c, u⟫ ^ 2 := by
  have hc := hp.measurable
  have hm := measurable_cellTest P hc u
  rw [variance_eq_sub (memLp_two_of_abs_le hm (abs_cellTest_le P u))]
  have h1 : ∫ y, cellTest P c u y ∂P =
      ∑ j, P.real (c ⁻¹' {j}) * (u j / √(P.real (c ⁻¹' {j}))) :=
    integral_comp_cell P hc fun j => u j / √(P.real (c ⁻¹' {j}))
  have h2 : ∫ y, cellTest P c u y ^ 2 ∂P =
      ∑ j, P.real (c ⁻¹' {j}) * (u j / √(P.real (c ⁻¹' {j}))) ^ 2 :=
    integral_comp_cell P hc fun j => (u j / √(P.real (c ⁻¹' {j}))) ^ 2
  have h3 : ∑ j, P.real (c ⁻¹' {j}) * (u j / √(P.real (c ⁻¹' {j}))) ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, Real.sq_sqrt measureReal_nonneg, Real.norm_eq_abs, sq_abs,
      mul_div_cancel₀ _ (hp.real_pos P j).ne']
  have h4 : ∑ j, P.real (c ⁻¹' {j}) * (u j / √(P.real (c ⁻¹' {j}))) = ⟪rootWeights P c, u⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rootWeights, RCLike.inner_apply, RCLike.conj_to_real]
    have h5 : √(P.real (c ⁻¹' {j})) ≠ 0 := (Real.sqrt_pos.2 (hp.real_pos P j)).ne'
    have h6 := Real.mul_self_sqrt (measureReal_nonneg (μ := P) (s := c ⁻¹' {j}))
    rw [← mul_div_assoc, div_eq_iff h5]
    linear_combination -(u j) * h6
  simp only [Pi.pow_apply]
  rw [h2, h3, h1, h4]

omit [IsProbabilityMeasure P] in
theorem measurable_normalizedCells (hc : Measurable c) (n : ℕ) :
    Measurable (normalizedCells P c (n := n)) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j => ?_)
  have h1 : Measurable fun x : Fin n → E => (cellCount c x j : ℝ) := by
    have h2 (x : Fin n → E) : (cellCount c x j : ℝ) =
        ∑ i, ({j} : Set (Fin (J + 1))).indicator (fun _ => (1 : ℝ)) (c (x i)) := by
      rw [sum_comp_eq_sum_cellCount x c]
      simp [Set.indicator_apply]
    simp only [h2]
    exact Finset.measurable_fun_sum _ fun i _ =>
      (Measurable.of_discrete (f := ({j} : Set (Fin (J + 1))).indicator fun _ => (1 : ℝ))).comp
        (hc.comp (measurable_pi_apply i))
  fun_prop

end Cells

section Limit

variable {E : Type u} [MeasurableSpace E] {J : ℕ} [NeZero J] {P : Measure E}
  [IsProbabilityMeasure P] {c : E → Fin (J + 1)} {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω → Fin n → E} {σ : ℝ}

omit [NeZero J] in



theorem tendstoInDistribution_normalizedCells (hX : ∀ n, Measurable (X n))
    (hp : PositiveCells P c) (h : ∀ (f : E → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
      Tendsto (fun n => ∫ ω, Complex.exp ((samplingError P f (X n ω) : ℝ) * Complex.I) ∂(μ n)) atTop
        (𝓝 (Real.exp (-(σ ^ 2 / 2 * Var[f; P])) : ℂ))) :
    TendstoInDistribution (fun n ω => normalizedCells P c (X n ω)) atTop id μ
      (projectedGaussian (rootWeights P c) σ) := by
  have hm (n : ℕ) : Measurable fun ω => normalizedCells P c (X n ω) :=
    (measurable_normalizedCells P hp.measurable n).comp (hX n)
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
    fun u => ?_
  rw [Measure.map_id, charFun_projectedGaussian (norm_rootWeights P hp.measurable),
    ← variance_cellTest P hp u]
  refine (h (cellTest P c u) _ (measurable_cellTest P hp.measurable u)
    (abs_cellTest_le P u)).congr fun n => ?_
  rw [charFun_apply, integral_map (hm n).aemeasurable (by fun_prop)]
  simp only [inner_normalizedCells P hp.measurable]



theorem tendstoInDistribution_pearson (hX : ∀ n, Measurable (X n)) (hp : PositiveCells P c)
    (h : ∀ (f : E → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
      Tendsto (fun n => ∫ ω, Complex.exp ((samplingError P f (X n ω) : ℝ) * Complex.I) ∂(μ n)) atTop
        (𝓝 (Real.exp (-(σ ^ 2 / 2 * Var[f; P])) : ℂ))) :
    TendstoInDistribution (fun n ω => pearson P c (X n ω)) atTop (fun t => σ ^ 2 * t) μ
      (chiSquared J) := by
  have h1 := (tendstoInDistribution_normalizedCells hX hp h).continuous_comp
    (g := fun w => ‖w‖ ^ 2) (by fun_prop)
  have h2 (n : ℕ) : ((fun w : EuclideanSpace ℝ (Fin (J + 1)) => ‖w‖ ^ 2) ∘
      fun ω => normalizedCells P c (X n ω)) = fun ω => pearson P c (X n ω) :=
    funext fun ω => norm_sq_normalizedCells P (X n ω)
  have h3 := h1.tendsto
  have h4 := h1.forall_aemeasurable
  simp only [h2] at h3 h4
  refine ⟨h4, by fun_prop, ?_⟩
  refine h3.trans (le_of_eq (congrArg 𝓝 (ProbabilityMeasure.toMeasure_injective ?_)))
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Function.comp_id]
  exact map_norm_sq_projectedGaussian (Nat.pos_of_neZero J)
    (norm_rootWeights P hp.measurable) σ

omit [NeZero J] in
 
theorem chiSquared_singleton (r : ℝ) : chiSquared J {r} = 0 := by
  rw [StatLean.MultipleTesting.chiSquared, gammaMeasure]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton r)

omit [IsProbabilityMeasure P] in
 
theorem tendsto_measure_pearson_gt {κ : ℝ} (hκ : 0 < κ)
    (h : TendstoInDistribution (fun n ω => pearson P c (X n ω)) atTop (fun t => κ * t) μ
      (chiSquared J)) (r : ℝ) :
    Tendsto (fun n => μ n {ω | r < pearson P c (X n ω)}) atTop
      (𝓝 (chiSquared J (Ioi (r / κ)))) := by
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Ioi r) (by
      rw [frontier_Ioi, Measure.coe_toProbabilityMeasure,
        Measure.map_apply (by fun_prop) (measurableSet_singleton r)]
      have h2 : (fun t : ℝ => κ * t) ⁻¹' {r} = {r / κ} := by
        ext t
        simp only [mem_preimage, mem_singleton_iff]
        rw [eq_div_iff hκ.ne', mul_comm]
      rw [h2, chiSquared_singleton])
  have h3 : (fun t : ℝ => κ * t) ⁻¹' Ioi r = Ioi (r / κ) := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    rw [div_lt_iff₀ hκ, mul_comm]
  simp only [Measure.coe_toProbabilityMeasure] at h1
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, h3] at h1
  refine h1.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Ioi]
  rfl

end Limit

end CovarianceLoss.GaussianInterval
