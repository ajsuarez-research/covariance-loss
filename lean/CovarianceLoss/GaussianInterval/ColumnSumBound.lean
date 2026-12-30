import CovarianceLoss.Intervention.CountableState

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Intervention
open scoped ENNReal NNReal Topology RealInnerProductSpace lp InnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E]



theorem tsum_weighted_rows {ι κ : Type*} {K : ι → κ → ℝ} (h0 : ∀ x y, 0 ≤ K x y)
    (h1 : ∀ x, HasSum (K x) 1) {w : ι → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : Summable w) :
    Summable (fun y => ∑' x, K x y * w x) ∧
      ∑' y, ∑' x, K x y * w x = ∑' x, w x * ∑' y, K x y ∧
      ∑' x, w x * ∑' y, K x y = ∑' x, w x := by
  have hrow (x : ι) : ∑' y, K x y * w x = w x := by
    rw [tsum_mul_right, (h1 x).tsum_eq, one_mul]
  have hF : 0 ≤ fun p : ι × κ => K p.1 p.2 * w p.1 := fun p => mul_nonneg (h0 _ _) (hw0 _)
  have hs : Summable fun p : ι × κ => K p.1 p.2 * w p.1 := by
    rw [summable_prod_of_nonneg hF]
    refine ⟨fun x => (h1 x).summable.mul_right (w x), ?_⟩
    simpa only [hrow] using hw
  have h2 (x : ι) : w x * ∑' y, K x y = w x := by rw [(h1 x).tsum_eq, mul_one]
  refine ⟨hs.prod_symm.prod, ?_, tsum_congr h2⟩
  rw [tsum_congr h2, ← tsum_congr hrow]
  exact Summable.tsum_comm (f := fun x y => K x y * w x) hs

section Kernel

variable (M : Kernel E E) {c : ℝ≥0}

theorem summable_column (hc : ∀ y, ∑' x, M x {y} ≤ c) (y : E) :
    Summable (fun x => (M x).real {y}) ∧ ∑' x, (M x).real {y} ≤ c := by
  have h1 : ∑' x, M x {y} ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hc y)
  refine ⟨ENNReal.summable_toReal h1, ?_⟩
  change ∑' x, (M x {y}).toReal ≤ c
  rw [← ENNReal.tsum_toReal_eq fun x => ne_top_of_tsum_ne_top h1 x]
  exact ENNReal.toReal_le_coe_of_le_coe (hc y)

variable [MeasurableSingletonClass E] [Countable E]

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
 
theorem pointFeature_apply (y z : E) :
    (pointFeature y : ℓ²(E, ℝ)) z = ({y} : Set E).indicator (fun _ => (1 : ℝ)) z := by
  classical
  by_cases hz : z = y
  · rw [hz, pointFeature, lp.single_apply_self, Set.indicator_of_mem (Set.mem_singleton y)]
  · rw [pointFeature, lp.single_apply_ne _ _ _ hz, Set.indicator_of_notMem (by simpa using hz)]

 
theorem hasSum_row [IsMarkovKernel M] (x : E) : HasSum (fun y => (M x).real {y}) 1 := by
  have h1 : ∑' y, M x {y} = 1 := by
    have h := lintegral_countable' (μ := M x) fun _ => 1
    simp only [one_mul, lintegral_one, measure_univ] at h
    exact h.symm
  have h2 : ∑' y, M x {y} ≠ ∞ := h1 ▸ ENNReal.one_ne_top
  have h3 := (ENNReal.summable_toReal h2).hasSum
  rwa [← ENNReal.tsum_toReal_eq fun y => ne_top_of_tsum_ne_top h2 y, h1, ENNReal.toReal_one] at h3

omit [Countable E] in
 
theorem tsum_dirac_singleton (y : E) : ∑' x, (Measure.dirac x : Measure E) {y} = 1 := by
  classical
  rw [tsum_eq_single y fun x hx => by
    rw [Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_of_notMem (by simpa)]]
  simp

variable [IsMarkovKernel M]

 
theorem averageOp_pointFeature_apply (hc : ∀ y, ∑' x, M x {y} ≤ c) (x y : E) :
    averageOp M hc (pointFeature y) x = (M x).real {y} := by
  rw [averageOp_apply]
  simp only [pointFeature_apply]
  rw [integral_indicator (measurableSet_singleton y), setIntegral_const, smul_eq_mul, mul_one]

 
theorem hasSum_transposeOp (hc : ∀ y, ∑' x, M x {y} ≤ c) (z : ℓ²(E, ℝ)) (y : E) :
    HasSum (fun x => (M x).real {y} * z x) (transposeOp M hc z y) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (averageOp M hc (pointFeature y)) z
  rw [← inner_pointFeature, transposeOp, ContinuousLinearMap.adjoint_inner_right]
  refine h.congr_fun fun x => ?_
  rw [averageOp_pointFeature_apply, RCLike.inner_apply, conj_trivial, mul_comm]

 
theorem sq_transposeOp_apply_le (hc : ∀ y, ∑' x, M x {y} ≤ c) (z : ℓ²(E, ℝ)) (y : E) :
    Summable (fun x => (M x).real {y} * z x ^ 2) ∧
      transposeOp M hc z y ^ 2 ≤
        (∑' x, (M x).real {y}) * ∑' x, (M x).real {y} * z x ^ 2 := by
  have h1 := (summable_column M hc y).1
  have h2 (x : E) : z x ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := lp.norm_apply_le_norm (by norm_num) z x
    rw [Real.norm_eq_abs] at h
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have h3 : Summable fun x => (M x).real {y} * z x ^ 2 :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg measureReal_nonneg (sq_nonneg _))
      (fun x => mul_le_mul_of_nonneg_left (h2 x) measureReal_nonneg) (h1.mul_right (‖z‖ ^ 2))
  refine ⟨h3, le_of_tendsto_of_tendsto' ((hasSum_transposeOp M hc z y).pow 2)
    (Tendsto.mul h1.hasSum h3.hasSum) fun s => ?_⟩
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun x _ => measureReal_nonneg)
    (fun x _ => mul_nonneg measureReal_nonneg (sq_nonneg _)) fun x _ => by
      rw [mul_pow, sq ((M x).real {y}), mul_assoc]

 
theorem tsum_column_sq (z : ℓ²(E, ℝ)) :
    Summable (fun y => ∑' x, (M x).real {y} * z x ^ 2) ∧
      ∑' y, ∑' x, (M x).real {y} * z x ^ 2 = ∑' x, z x ^ 2 * ∑' y, (M x).real {y} ∧
      ∑' x, z x ^ 2 * ∑' y, (M x).real {y} = ‖z‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := tsum_weighted_rows (fun x y => measureReal_nonneg (μ := M x) (s := {y}))
    (hasSum_row M) (fun x => sq_nonneg (z x)) (hasSum_sq z).summable
  exact ⟨h1, h2, h3.trans (hasSum_sq z).tsum_eq⟩




theorem sq_norm_transposeOp_le (hc : ∀ y, ∑' x, M x {y} ≤ c) (z : ℓ²(E, ℝ)) :
    ‖transposeOp M hc z‖ ^ 2 ≤
        ∑' y, (∑' x, (M x).real {y}) * ∑' x, (M x).real {y} * z x ^ 2 ∧
      ∑' y, (∑' x, (M x).real {y}) * ∑' x, (M x).real {y} * z x ^ 2 ≤
        c * ∑' x, z x ^ 2 * ∑' y, (M x).real {y} ∧
      c * ∑' x, z x ^ 2 * ∑' y, (M x).real {y} = c * ‖z‖ ^ 2 := by
  obtain ⟨hG, h3, h4⟩ := tsum_column_sq M z
  have hG0 (y : E) : 0 ≤ ∑' x, (M x).real {y} * z x ^ 2 :=
    tsum_nonneg fun x => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have h1 (y : E) : (∑' x, (M x).real {y}) * ∑' x, (M x).real {y} * z x ^ 2 ≤
      c * ∑' x, (M x).real {y} * z x ^ 2 :=
    mul_le_mul_of_nonneg_right (summable_column M hc y).2 (hG0 y)
  have h2 : Summable fun y => (∑' x, (M x).real {y}) * ∑' x, (M x).real {y} * z x ^ 2 :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (tsum_nonneg fun _ => measureReal_nonneg) (hG0 y))
      h1 (hG.mul_left _)
  refine ⟨?_, ?_, by rw [h4]⟩
  · rw [← (hasSum_sq (transposeOp M hc z)).tsum_eq]
    exact (hasSum_sq _).summable.tsum_le_tsum (fun y => (sq_transposeOp_apply_le M hc z y).2) h2
  · refine (h2.tsum_le_tsum h1 (hG.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, h3]

end Kernel

section SignedMeasure

variable [MeasurableSingletonClass E] [Countable E]

theorem integrable_pointFeature_finite (r : Measure E) [IsFiniteMeasure r] :
    Integrable (pointFeature (E := E)) r :=
  Integrable.of_bound stronglyMeasurable_pointFeature.aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_pointFeature x).le)

 
theorem integral_pointFeature_apply (r : Measure E) [IsFiniteMeasure r] (x : E) :
    (∫ y, pointFeature y ∂r : ℓ²(E, ℝ)) x = r.real {x} := by
  rw [← inner_pointFeature, ← integral_inner (integrable_pointFeature_finite r)]
  have h (y : E) : ⟪(pointFeature x : ℓ²(E, ℝ)), pointFeature y⟫_ℝ =
      ({x} : Set E).indicator (fun _ => (1 : ℝ)) y := by
    rw [real_inner_comm, inner_pointFeature, pointFeature_apply]
  simp only [h]
  rw [integral_indicator (measurableSet_singleton x), setIntegral_const, smul_eq_mul, mul_one]



theorem integral_signedMeasure_pointFeature_apply (ν : SignedMeasure E) (x : E) :
    (∫ᵛ y, pointFeature y ∂<•ν : ℓ²(E, ℝ)) x = ν {x} := by
  rw [integral_signedMeasure_eq ν (integrable_pointFeature_finite _)
    (integrable_pointFeature_finite _), FunLike.coe_sub, Pi.sub_apply, integral_pointFeature_apply,
    integral_pointFeature_apply]
  conv_rhs => rw [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x),
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x)]

variable (M : Kernel E E) [IsMarkovKernel M] {c : ℝ≥0}



theorem integral_signedMeasure_average_pointFeature (hc : ∀ y, ∑' x, M x {y} ≤ c)
    (ν : SignedMeasure E) :
    ∫ᵛ x, (∫ z, pointFeature z ∂(M x)) ∂<•ν = transposeOp M hc (∫ᵛ x, pointFeature x ∂<•ν) ∧
      ∀ y, HasSum (fun x => (M x).real {y} * ν {x})
        ((∫ᵛ x, (∫ z, pointFeature z ∂(M x)) ∂<•ν : ℓ²(E, ℝ)) y) := by
  have hi (r : Measure E) [IsFiniteMeasure r] := integrable_pointFeature_finite r
  have h1 (r : Measure E) [IsFiniteMeasure r] :
      ∫ x, (∫ z, pointFeature z ∂(M x)) ∂r = transposeOp M hc (∫ x, pointFeature x ∂r) := by
    simp only [← transposeOp_pointFeature M hc]
    exact (transposeOp M hc).integral_comp_comm (hi r)
  have hiM (r : Measure E) [IsFiniteMeasure r] :
      Integrable (fun x => ∫ z, pointFeature z ∂(M x)) r := by
    simp only [← transposeOp_pointFeature M hc]
    exact (transposeOp M hc).integrable_comp (hi r)
  have h2 : ∫ᵛ x, (∫ z, pointFeature z ∂(M x)) ∂<•ν =
      transposeOp M hc (∫ᵛ x, pointFeature x ∂<•ν) := by
    rw [integral_signedMeasure_eq ν (hiM _) (hiM _), integral_signedMeasure_eq ν (hi _) (hi _),
      map_sub, h1, h1]
  refine ⟨h2, fun y => ?_⟩
  rw [h2]
  simpa only [integral_signedMeasure_pointFeature_apply] using
    hasSum_transposeOp M hc (∫ᵛ x, pointFeature x ∂<•ν) y

end SignedMeasure

end CovarianceLoss.GaussianInterval
