import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import CovarianceLoss.Intervention.PolicyRule










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology RealInnerProductSpace lp InnerProductSpace

universe u

variable {E : Type u}

 
noncomputable def pointFeature (x : E) : ℓ²(E, ℝ) := by
  classical
  exact lp.single 2 x 1

theorem inner_pointFeature (x : E) (z : ℓ²(E, ℝ)) : ⟪pointFeature x, z⟫_ℝ = z x := by
  classical
  rw [pointFeature, lp.inner_single_left]
  simp

theorem norm_pointFeature (x : E) : ‖pointFeature x‖ = 1 := by
  classical
  rw [pointFeature, lp.norm_single (by norm_num)]
  simp

 
instance [Countable E] : SecondCountableTopology ℓ²(E, ℝ) := by
  classical
  have b : HilbertBasis E ℝ ℓ²(E, ℝ) := default
  have h1 : TopologicalSpace.IsSeparable
      ((Submodule.span ℝ (Set.range b)).topologicalClosure : Set ℓ²(E, ℝ)) :=
    ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
  rw [b.dense_span, Submodule.top_coe] at h1
  have : TopologicalSpace.SeparableSpace ℓ²(E, ℝ) := TopologicalSpace.isSeparable_univ_iff.1 h1
  exact UniformSpace.secondCountable_of_separable _

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

theorem stronglyMeasurable_pointFeature : StronglyMeasurable (pointFeature (E := E)) :=
  .of_discrete

theorem integrable_pointFeature (p : Measure E) [IsProbabilityMeasure p] :
    Integrable (pointFeature (E := E)) p :=
  Integrable.of_bound stronglyMeasurable_pointFeature.aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_pointFeature x).le)

 
theorem inner_integral_pointFeature (p : Measure E) [IsProbabilityMeasure p] (z : ℓ²(E, ℝ)) :
    ⟪∫ x, pointFeature x ∂p, z⟫_ℝ = ∫ x, z x ∂p := by
  rw [real_inner_comm, ← integral_inner (integrable_pointFeature p)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    beta_reduce
    rw [real_inner_comm, inner_pointFeature])

section Average

variable (M : Kernel E E) [IsMarkovKernel M] {c : ℝ≥0}

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
theorem hasSum_sq (z : ℓ²(E, ℝ)) : HasSum (fun y => z y ^ 2) (‖z‖ ^ 2) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) z z
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun y => ?_
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]



theorem sum_sq_average_le (hc : ∀ y, ∑' x, M x {y} ≤ c) (z : ℓ²(E, ℝ)) (s : Finset E) :
    ∑ x ∈ s, (∫ y, z y ∂(M x)) ^ 2 ≤ c * ‖z‖ ^ 2 := by
  have hz : StronglyMeasurable fun y => z y := .of_discrete
  have hzB (y : E) : ‖z y‖ ≤ ‖z‖ := lp.norm_apply_le_norm (by norm_num) z y
  have h1 (x : E) : ENNReal.ofReal ((∫ y, z y ∂(M x)) ^ 2) ≤
      ∑' y, ENNReal.ofReal (z y ^ 2) * M x {y} := by
    have h2 : MemLp (fun y => z y) 2 (M x) :=
      MemLp.of_bound hz.aestronglyMeasurable ‖z‖ (ae_of_all _ hzB)
    have h3 := variance_nonneg (fun y => z y) (M x)
    rw [variance_eq_sub h2, sub_nonneg] at h3
    rw [← lintegral_countable', ← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq
      (ae_of_all _ fun y => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h3
  have h4 : ENNReal.ofReal (∑ x ∈ s, (∫ y, z y ∂(M x)) ^ 2) ≤ ENNReal.ofReal (c * ‖z‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _]
    calc ∑ x ∈ s, ENNReal.ofReal ((∫ y, z y ∂(M x)) ^ 2)
        ≤ ∑ x ∈ s, ∑' y, ENNReal.ofReal (z y ^ 2) * M x {y} := sum_le_sum fun x _ => h1 x
      _ ≤ ∑' x, ∑' y, ENNReal.ofReal (z y ^ 2) * M x {y} := sum_le_tsum s
      _ = ∑' y, ENNReal.ofReal (z y ^ 2) * ∑' x, M x {y} := by
          rw [tsum_comm]
          exact tsum_congr fun y => ENNReal.tsum_mul_left
      _ ≤ ∑' y, ENNReal.ofReal (z y ^ 2) * c :=
          tsum_le_tsum fun y => mul_le_mul_of_nonneg_left (hc y) zero_le
      _ = ENNReal.ofReal (c * ‖z‖ ^ 2) := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun y => sq_nonneg _)
            (hasSum_sq z).summable, (hasSum_sq z).tsum_eq, mul_comm,
            ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

theorem integrable_coord (z : ℓ²(E, ℝ)) (p : Measure E) [IsProbabilityMeasure p] :
    Integrable (fun y => z y) p :=
  Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖z‖
    (ae_of_all _ fun y => lp.norm_apply_le_norm (by norm_num) z y)

 
noncomputable def averageOp (hc : ∀ y, ∑' x, M x {y} ≤ c) : ℓ²(E, ℝ) →L[ℝ] ℓ²(E, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun x => ∫ y, z y ∂(M x), memℓp_gen' (C := c * ‖z‖ ^ 2) fun s => by
        simpa using sum_sq_average_le M hc z s⟩
      map_add' := fun z w => by
        ext x
        exact integral_add (integrable_coord z (M x)) (integrable_coord w (M x))
      map_smul' := fun r z => by
        ext x
        exact integral_const_mul r fun y => z y }
    (√c) fun z => by
      refine lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun s => ?_
      have h := sum_sq_average_le M hc z s
      have h1 : (√(c : ℝ) * ‖z‖) ^ 2 = c * ‖z‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt c.coe_nonneg]
      rw [← h1] at h
      simpa using h

theorem averageOp_apply (hc : ∀ y, ∑' x, M x {y} ≤ c) (z : ℓ²(E, ℝ)) (x : E) :
    averageOp M hc z x = ∫ y, z y ∂(M x) :=
  rfl

 
noncomputable def transposeOp (hc : ∀ y, ∑' x, M x {y} ≤ c) : ℓ²(E, ℝ) →L[ℝ] ℓ²(E, ℝ) :=
  ContinuousLinearMap.adjoint (averageOp M hc)

 
theorem norm_transposeOp_le (hc : ∀ y, ∑' x, M x {y} ≤ c) : ‖transposeOp M hc‖ ≤ √c := by
  rw [transposeOp, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

 
theorem transposeOp_pointFeature (hc : ∀ y, ∑' x, M x {y} ≤ c) (x : E) :
    transposeOp M hc (pointFeature x) = ∫ y, pointFeature y ∂(M x) := by
  refine ext_inner_right ℝ fun z => ?_
  rw [transposeOp, ContinuousLinearMap.adjoint_inner_left, inner_pointFeature,
    inner_integral_pointFeature, averageOp_apply]



theorem operatorCriterion_pointFeature (hc : ∀ y, ∑' x, M x {y} ≤ c) :
    OperatorCriterion (fun y => M y) pointFeature (transposeOp M hc) := by
  refine (operatorCriterion_iff stronglyMeasurable_pointFeature
    (fun y => (norm_pointFeature y).le) .of_discrete).2 fun y z => ?_
  rw [map_sub, transposeOp_pointFeature, transposeOp_pointFeature]

end Average

section Mixtures

variable {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)



noncomputable def Mixture.columnOperators {c : ℝ≥0}
    (hc : ∀ i (x : Fin i → E) (y : E), ∑' z, M.kernel i (x, z) {y} ≤ c) :
    M.BoundedOperators pointFeature (√c) where
  op i x := transposeOp ((M.kernel i).sectR x) (hc i x)
  norm_op_le _ _ := norm_transposeOp_le _ _
  criterion i x := operatorCriterion_pointFeature ((M.kernel i).sectR x) (hc i x)

omit [Countable E] [MeasurableSingletonClass E] in
 
theorem tsum_kernel_le_card [Fintype E] (K : Kernel E E) [IsMarkovKernel K] (y : E) :
    ∑' x, K x {y} ≤ (Fintype.card E : ℝ≥0) := by
  rw [tsum_fintype]
  refine (sum_le_sum fun x _ => prob_le_one).trans ?_
  simp




noncomputable def Mixture.finiteOperators [Fintype E] :
    M.BoundedOperators pointFeature √((Fintype.card E : ℝ≥0) : ℝ) :=
  M.columnOperators fun i x y => tsum_kernel_le_card ((M.kernel i).sectR x) y

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem exists_eq_apply_pointFeature [Fintype E] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : E → H) :
    ∃ T : ℓ²(E, ℝ) →L[ℝ] H, ∀ x, T (pointFeature x) = Φ x := by
  classical
  refine ⟨∑ y, (innerSL ℝ (pointFeature y)).smulRight (Φ y), fun x => ?_⟩
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_pointFeature]
  rw [sum_eq_single x]
  · rw [pointFeature, lp.single_apply_self, one_smul]
  · intro y _ hy
    rw [pointFeature, lp.single_apply_ne _ _ _ hy, zero_smul]
  · exact fun h => absurd (mem_univ x) h

end Mixtures

end CovarianceLoss.Intervention
