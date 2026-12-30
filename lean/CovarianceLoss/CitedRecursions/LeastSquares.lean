import CovarianceLoss.CitedRecursions.RunningMean
import CovarianceLoss.DirectPosterior.SquareMartingale
import CovarianceLoss.FeatureCovariance
import CovarianceLoss.GaussianInterval.SamplingSecondMoment
import CovarianceLoss.RegressionGaussian









































namespace CovarianceLoss.CitedRecursions

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open CovarianceLoss.HilbertCoupling CovarianceLoss.HilbertCoupling.FixedDesign
open CovarianceLoss.GaussianInterval
open scoped NNReal ENNReal RealInnerProductSpace

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
structure PositiveDefinite (T : H →L[ℝ] H) : Prop where
  symm : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫
  pos : ∀ u, u ≠ 0 → 0 < ⟪u, T u⟫

namespace PositiveDefinite

variable {T : H →L[ℝ] H}

theorem isPositive (h : PositiveDefinite T) : T.IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff T).2 ⟨h.symm, fun u => ?_⟩
  rw [h.symm]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · exact (h.pos u hu).le

theorem isUnit [FiniteDimensional ℝ H] (h : PositiveDefinite T) : IsUnit T := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro u hu
  by_contra hne
  have h1 := h.pos u hne
  rw [show T u = 0 from hu, inner_zero_right] at h1
  exact lt_irrefl _ h1

theorem smul {c : ℝ} (hc : 0 < c) (h : PositiveDefinite T) : PositiveDefinite (c • T) where
  symm u v := by
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, h.symm]
  pos u hu := by
    simp only [smul_apply, real_inner_smul_right]
    exact mul_pos hc (h.pos u hu)

theorem inverse [FiniteDimensional ℝ H] (h : PositiveDefinite T) :
    PositiveDefinite (Ring.inverse T) := by
  have h1 (u : H) : T (Ring.inverse T u) = u :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel T h.isUnit) u
  refine ⟨fun u v => ?_, fun u hu => ?_⟩
  · conv_lhs => rw [← h1 v]
    conv_rhs => rw [← h1 u]
    rw [h.symm]
  · have h2 : Ring.inverse T u ≠ 0 := fun h3 => hu (by rw [← h1 u, h3, map_zero])
    have h4 := h.pos _ h2
    rwa [h1, real_inner_comm] at h4

end PositiveDefinite

 
theorem eq_sum_rankOne {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) (T : H →L[ℝ] H) :
    T = ∑ i, ∑ j, ⟪b i, T (b j)⟫ • rankOne ℝ (b i) (b j) := by
  ext u
  have h1 : T u = ∑ j, ⟪b j, u⟫ • T (b j) := by
    conv_lhs => rw [← b.sum_repr u]
    simp [map_sum, b.repr_apply_apply]
  rw [h1, Finset.sum_comm, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← b.sum_repr (T (b j))]
  rw [sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, rankOne_apply, b.repr_apply_apply, smul_smul, smul_smul, mul_comm]



theorem tendsto_of_quadraticForms [FiniteDimensional ℝ H] {T : ℕ → H →L[ℝ] H} {L : H →L[ℝ] H}
    (hT : ∀ n, (T n).IsPositive) (hL : L.IsPositive)
    (h : ∀ u, Tendsto (fun n => ⟪u, T n u⟫) atTop (𝓝 ⟪u, L u⟫)) : Tendsto T atTop (𝓝 L) := by
  let b := stdOrthonormalBasis ℝ H
  have h1 (u v : H) : Tendsto (fun n => ⟪u, T n v⟫) atTop (𝓝 ⟪u, L v⟫) := by
    have h2 (A : H →L[ℝ] H) (hA : A.IsPositive) :
        ⟪u, A v⟫ = (⟪u + v, A (u + v)⟫ - ⟪u, A u⟫ - ⟪v, A v⟫) / 2 := by
      have h3 := real_polarize A hA v u
      simp only [real_inner_comm] at h3 ⊢
      rw [h3, add_comm u v]
      ring
    rw [h2 L hL]
    simp only [h2 _ (hT _)]
    exact (((h _).sub (h _)).sub (h _)).div_const 2
  rw [eq_sum_rankOne b L]
  refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (h1 (b i) (b j)).smul_const (rankOne ℝ (b i) (b j))).congr fun n => ?_
  exact (eq_sum_rankOne b (T n)).symm

 
theorem eq_of_quadraticForms {T L : H →L[ℝ] H} (hT : T.IsPositive) (hL : L.IsPositive)
    (h : ∀ u, ⟪u, T u⟫ = ⟪u, L u⟫) : T = L := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  have h1 (w : H) : ⟪T w, w⟫ = ⟪L w, w⟫ := by
    rw [real_inner_comm, h, real_inner_comm]
  rw [real_polarize _ hT u v, real_polarize _ hL u v, h1, h1, h1]

theorem inner_sum_rankOne {ι : Type*} [Fintype ι] (w : ι → H) (u : H) :
    ⟪u, (∑ i, rankOne ℝ (w i) (w i)) u⟫ = ∑ i, ⟪u, w i⟫ ^ 2 := by
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rankOne_apply, real_inner_smul_right, real_inner_comm u (w i), sq]

theorem isPositive_sum_rankOne {ι : Type*} [Fintype ι] (w : ι → H) :
    (∑ i, rankOne ℝ (w i) (w i)).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun i _ => isPositive_rankOne_self (w i)

variable {w : ℕ → H}

 
theorem hasSum_rankOne [CompleteSpace H] (hw : Summable fun j => ‖w j‖ ^ 2) :
    HasSum (fun j => rankOne ℝ (w j) (w j)) (∑' j, rankOne ℝ (w j) (w j)) := by
  refine (Summable.of_norm (hw.congr fun j => ?_)).hasSum
  rw [norm_rankOne, sq]

theorem hasSum_inner_mul_inner [CompleteSpace H] (hw : Summable fun j => ‖w j‖ ^ 2) (u v : H) :
    HasSum (fun j => ⟪u, w j⟫ * ⟪v, w j⟫) ⟪u, (∑' j, rankOne ℝ (w j) (w j)) v⟫ := by
  have h1 := (hasSum_rankOne hw).mapL ((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H v))
  refine h1.congr_fun fun j => ?_
  change _ = ⟪u, ⟪w j, v⟫ • w j⟫
  rw [real_inner_smul_right, real_inner_comm v (w j), mul_comm]

theorem hasSum_sq_inner [CompleteSpace H] (hw : Summable fun j => ‖w j‖ ^ 2) (u : H) :
    HasSum (fun j => ⟪u, w j⟫ ^ 2) ⟪u, (∑' j, rankOne ℝ (w j) (w j)) u⟫ := by
  simpa only [sq] using hasSum_inner_mul_inner hw u u

theorem isPositive_tsum_rankOne [CompleteSpace H] (hw : Summable fun j => ‖w j‖ ^ 2) :
    (∑' j, rankOne ℝ (w j) (w j)).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨fun u v => ?_, fun u => ?_⟩
  · change ⟪(∑' j, rankOne ℝ (w j) (w j)) u, v⟫ = ⟪u, (∑' j, rankOne ℝ (w j) (w j)) v⟫
    rw [real_inner_comm]
    refine (hasSum_inner_mul_inner hw v u).unique ((hasSum_inner_mul_inner hw u v).congr_fun
      fun j => ?_)
    rw [mul_comm]
  · rw [real_inner_comm]
    exact (hasSum_sq_inner hw u).nonneg fun j => sq_nonneg _

end Operators

section Laws

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {L L' : Measure H} {b : H} {T : H →L[ℝ] H}



def IsNormalLaw (L : Measure H) (b : H) (T : H →L[ℝ] H) : Prop :=
  ∀ u : H, L.map (fun y => ⟪u, y⟫) = gaussianReal ⟪u, b⟫ ⟪u, T u⟫.toNNReal

theorem IsNormalLaw.isProbabilityMeasure (h : IsNormalLaw L b T) : IsProbabilityMeasure L := by
  have h1 : IsProbabilityMeasure (L.map fun y : H => ⟪(0 : H), y⟫) := by
    rw [h 0]
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).1 h1

theorem IsNormalLaw.map_const_add (h : IsNormalLaw L b T) (c : H) :
    IsNormalLaw (L.map fun y => c + y) (c + b) T := by
  intro u
  have h1 : (fun y : H => ⟪u, y⟫) ∘ (fun y => c + y) = (fun r => ⟪u, c⟫ + r) ∘ fun y => ⟪u, y⟫ :=
    funext fun y => inner_add_right u c y
  rw [Measure.map_map (by fun_prop) (by fun_prop), h1,
    ← Measure.map_map (by fun_prop) (by fun_prop), h u, gaussianReal_map_const_add,
    inner_add_right, add_comm]

 
theorem isNormalLaw_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    IsNormalLaw (multivariateGaussian b S) b (Matrix.toEuclideanCLM (𝕜 := ℝ) S) := by
  intro u
  rw [(measurePreserving_inner_multivariateGaussian hS u).map_eq]
  congr 2
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

 
theorem exists_isNormalLaw [FiniteDimensional ℝ H] (b : H) (hT : T.IsPositive) :
    ∃ L : Measure H, IsNormalLaw L b T := by
  have hs := hT.isSymmetric
  let l (i : Fin (Module.finrank ℝ H)) : ℝ := hs.eigenvalues rfl i
  let v := hs.eigenvectorBasis rfl
  have h1 (u : H) : ∑ i, ⟪u, √(l i) • v i⟫ ^ 2 = ⟪u, T u⟫ := by
    rw [← v.sum_inner_mul_inner u (T u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ⟪v i, T u⟫ = l i * ⟪u, v i⟫ := by
      have h3 : T (v i) = l i • v i := hs.apply_eigenvectorBasis rfl i
      rw [← hs.apply_clm, h3, real_inner_smul_left, real_inner_comm]
    have h4 : 0 ≤ l i := hT.toLinearMap.nonneg_eigenvalues rfl i
    rw [h2, real_inner_smul_right, mul_pow, Real.sq_sqrt h4]
    ring
  refine ⟨(blockLaw (fun i => √(l i) • v i) (gaussianReal 0 1)).map fun y => b + y, ?_⟩
  have h5 : IsNormalLaw (blockLaw (fun i => √(l i) • v i) (gaussianReal 0 1)) 0 T := by
    intro u
    rw [gaussian_block, inner_zero_right, ← h1 u,
      Real.toNNReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simpa using h5.map_const_add b

variable [CompleteSpace H]

 
theorem IsNormalLaw.unique (h : IsNormalLaw L b T) (h' : IsNormalLaw L' b T) : L = L' := by
  have h1 := h.isProbabilityMeasure
  have h2 := h'.isProbabilityMeasure
  let Q : ProbabilityMeasure H := ⟨L, h1⟩
  let R : ProbabilityMeasure H := ⟨L', h2⟩
  suffices h3 : Q = R from congrArg (fun M : ProbabilityMeasure H => (M : Measure H)) h3
  refine eq_of_inner_laws fun u => ProbabilityMeasure.toMeasure_injective ?_
  change L.map (fun y => ⟪u, y⟫) = L'.map fun y => ⟪u, y⟫
  rw [h u, h' u]

omit [SecondCountableTopology H] in
 
theorem inner_featureCovariance_id [IsProbabilityMeasure L] (hL : MemLp id 2 L) (u : H) :
    ⟪u, featureCovariance L id u⟫ = Var[fun y => ⟪u, y⟫; L] := by
  rw [real_inner_comm, featureCovariance, Measure.map_id, continuousLinearMapOfBilin_apply,
    covarianceBilin_self hL]

omit [SecondCountableTopology H] in
 
theorem featureCovariance_id_eq [IsProbabilityMeasure L] (hL : MemLp id 2 L) (hT : T.IsPositive)
    (h : ∀ u, Var[fun y => ⟪u, y⟫; L] = ⟪u, T u⟫) : featureCovariance L id = T := by
  refine eq_of_quadraticForms (featureCovariance_positive L id) hT fun u => ?_
  rw [inner_featureCovariance_id hL, h]

 
theorem variance_inner_of_mean_zero [IsProbabilityMeasure L] (hL : MemLp id 2 L)
    (h0 : ∫ y, y ∂L = 0) (u : H) : Var[fun y => ⟪u, y⟫; L] = ∫ y, ⟪u, y⟫ ^ 2 ∂L := by
  have h1 : Integrable (fun y : H => y) L := hL.integrable one_le_two
  refine variance_of_integral_eq_zero (by fun_prop) ?_
  rw [integral_inner h1, h0, inner_zero_right]

omit [SecondCountableTopology H] in
theorem featureCovariance_map_const_add [IsProbabilityMeasure L] (c : H) :
    featureCovariance (L.map fun y => c + y) id = featureCovariance L id := by
  rw [featureCovariance, featureCovariance, Measure.map_id, Measure.map_id,
    covarianceBilin_map_const_add]

theorem integral_map_const_add [IsProbabilityMeasure L] (hL : MemLp id 2 L) (c : H) :
    ∫ y, y ∂(L.map fun y => c + y) = c + ∫ y, y ∂L := by
  have h1 : Integrable (fun y : H => y) L := hL.integrable one_le_two
  rw [integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const c) h1,
    integral_const, probReal_univ, one_smul]

 
theorem IsNormalLaw.moments (h : IsNormalLaw L b T) (hT : T.IsPositive) :
    MemLp id 2 L ∧ ∫ y, y ∂L = b ∧ featureCovariance L id = T := by
  have hp := h.isProbabilityMeasure
  let L₀ := L.map fun y => -b + y
  have h0 : IsNormalLaw L₀ 0 T := by simpa using h.map_const_add (-b)
  have hp₀ := h0.isProbabilityMeasure
  obtain ⟨h1, h2, h3⟩ := centered_of_inner_gaussian (G := ⟨L₀, hp₀⟩)
    (v := fun u => ⟪u, T u⟫.toNNReal) fun u => by simpa using h0 u
  have hg : IsGaussian L₀ := h1
  have h4 : MemLp id 2 L₀ := IsGaussian.memLp_two_id
  have h5 : L = L₀.map fun y => b + y := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have h6 : featureCovariance L₀ id = T := by
    refine eq_of_quadraticForms (featureCovariance_positive L₀ id) hT fun u => ?_
    rw [real_inner_comm]
    exact (h3 u).trans (Real.coe_toNNReal _ (hT.inner_nonneg_right u))
  refine ⟨?_, ?_, ?_⟩
  · rw [h5]
    exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((memLp_const b).add h4)
  · rw [h5, integral_map_const_add h4]
    exact (congrArg (fun y => b + y) h2).trans (add_zero b)
  · rw [h5, featureCovariance_map_const_add, h6]

 
theorem moments_conv [IsProbabilityMeasure L] [IsProbabilityMeasure L'] (h : MemLp id 2 L)
    (h' : MemLp id 2 L') : MemLp id 2 (L ∗ L') ∧ ∫ y, y ∂(L ∗ L') = ∫ y, y ∂L + ∫ y, y ∂L' ∧
      featureCovariance (L ∗ L') id = featureCovariance L id + featureCovariance L' id := by
  have h1 : MemLp (fun p : H × H => p.1) 2 (L.prod L') :=
    h.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun p : H × H => p.2) 2 (L.prod L') :=
    h'.comp_measurePreserving measurePreserving_snd
  have h3 : MemLp id 2 (L ∗ L') :=
    (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 (h1.add h2)
  refine ⟨h3, ?_, featureCovariance_id_eq h3 ((featureCovariance_positive L id).add
    (featureCovariance_positive L' id)) fun u => ?_⟩
  · rw [Measure.conv, integral_map (by fun_prop) (by fun_prop),
      integral_add (h1.integrable one_le_two) (h2.integrable one_le_two),
      integral_fun_fst (f := fun y : H => y), integral_fun_snd (f := fun y : H => y)]
    simp
  · have h4 (M : Measure H) [IsProbabilityMeasure M] :
        Var[fun y => ⟪u, y⟫; M] = Var[id; M.map (innerSL ℝ u)] := by
      rw [variance_id_map (by fun_prop)]
      rfl
    have h5 (M : Measure H) [IsProbabilityMeasure M] (hM : MemLp id 2 M) :
        MemLp id 2 (M.map (innerSL ℝ u)) :=
      (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 (hM.const_inner (𝕜 := ℝ) u)
    have h6 (M : Measure H) [IsProbabilityMeasure M] :
        IsProbabilityMeasure (M.map (innerSL ℝ u)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have h7 := h6 L
    have h8 := h6 L'
    rw [add_apply, inner_add_right, inner_featureCovariance_id h, inner_featureCovariance_id h',
      h4, h4 L, h4 L', Measure.map_conv_continuousLinearMap, variance_conv_real (h5 L h) (h5 L' h')]

omit [CompleteSpace H] in
 
theorem IsNormalLaw.conv {b' : H} {T' : H →L[ℝ] H} (h : IsNormalLaw L b T)
    (h' : IsNormalLaw L' b' T') (hT : T.IsPositive) (hT' : T'.IsPositive) :
    IsNormalLaw (L ∗ L') (b + b') (T + T') := by
  intro u
  have h1 := h.isProbabilityMeasure
  have h2 := h'.isProbabilityMeasure
  change (L ∗ L').map (innerSL ℝ u) = _
  rw [Measure.map_conv_continuousLinearMap]
  change L.map (fun y => ⟪u, y⟫) ∗ L'.map (fun y => ⟪u, y⟫) = _
  rw [h u, h' u, gaussianReal_conv_gaussianReal, inner_add_right, add_apply, inner_add_right,
    Real.toNNReal_add (hT.inner_nonneg_right u) (hT'.inner_nonneg_right u)]

section Block

variable {ι : Type*} [Fintype ι] (w : ι → H) {P : Measure ℝ} [IsProbabilityMeasure P]

omit [CompleteSpace H] in
theorem memLp_block (hP : MemLp id 2 P) : MemLp id 2 (blockLaw w P) := by
  rw [blockLaw, memLp_map_measure_iff (by fun_prop) (measurable_block w).aemeasurable]
  exact memLp_finsetSum _ fun i _ => (ContinuousLinearMap.toSpanSingleton ℝ (w i)).comp_memLp'
    (hP.comp_measurePreserving (measurePreserving_eval (fun _ : ι => P) i))

theorem integral_block (hP : MemLp id 2 P) (h0 : ∫ e, e ∂P = 0) : ∫ y, y ∂(blockLaw w P) = 0 := by
  have h1 (i : ι) : Integrable (fun e : ι → ℝ => e i) (Measure.pi fun _ : ι => P) :=
    (hP.comp_measurePreserving (measurePreserving_eval (fun _ : ι => P) i)).integrable one_le_two
  rw [blockLaw, integral_map (measurable_block w).aemeasurable (by fun_prop)]
  simp only [block]
  rw [integral_finsetSum _ fun i _ => (h1 i).smul_const (w i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : (Measure.pi fun _ : ι => P).map (fun e => e i) = P :=
    (measurePreserving_eval (fun _ : ι => P) i).map_eq
  have h3 : ∫ e, e ∂((Measure.pi fun _ : ι => P).map fun e => e i) =
      ∫ e : ι → ℝ, e i ∂(Measure.pi fun _ : ι => P) :=
    integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
  rw [integral_smul_const, ← h3, h2, h0, zero_smul]

 
theorem featureCovariance_block (hP : MemLp id 2 P) (hv : Var[id; P] = 1) :
    featureCovariance (blockLaw w P) id = ∑ i, rankOne ℝ (w i) (w i) := by
  refine featureCovariance_id_eq (memLp_block w hP) (isPositive_sum_rankOne w) fun u => ?_
  rw [variance_block w hP hv, inner_sum_rankOne]

 
theorem integral_sq_inner_block (hP : MemLp id 2 P) (h0 : ∫ e, e ∂P = 0) (hv : Var[id; P] = 1)
    (u : H) : ∫ y, ⟪u, y⟫ ^ 2 ∂(blockLaw w P) = ∑ i, ⟪u, w i⟫ ^ 2 := by
  rw [← variance_block w hP hv u, variance_inner_of_mean_zero (memLp_block w hP)
    (integral_block w hP h0)]

omit [CompleteSpace H] in
 
theorem isNormalLaw_block :
    IsNormalLaw (blockLaw w (gaussianReal 0 1)) 0 (∑ i, rankOne ℝ (w i) (w i)) := by
  intro u
  rw [gaussian_block, inner_sum_rankOne, inner_zero_right,
    Real.toNNReal_sum_of_nonneg fun _ _ => sq_nonneg _]

end Block

end Laws

section Series

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {w : ℕ → H} {P : Measure ℝ} [IsProbabilityMeasure P]

 
noncomputable def series (w : ℕ → H) (e : ℕ → ℝ) : H :=
  limUnder atTop fun k => ∑ j ∈ Finset.range k, e j • w j

 
noncomputable def seriesLaw (w : ℕ → H) (P : Measure ℝ) : Measure H :=
  (Measure.infinitePi fun _ : ℕ => P).map (series w)

theorem measurable_partialSum (w : ℕ → H) (k : ℕ) :
    Measurable fun e : ℕ → ℝ => ∑ j ∈ Finset.range k, e j • w j := by
  fun_prop

theorem map_partialSum (w : ℕ → H) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun e => ∑ j ∈ Finset.range k, e j • w j) =
      blockLaw (fun i : Fin k => w i) P := by
  rw [blockLaw, ← map_samplePrefix,
    Measure.map_map (measurable_block _) (measurable_samplePrefix k)]
  refine congrArg (fun f => (Measure.infinitePi fun _ : ℕ => P).map f) (funext fun e => ?_)
  rw [Finset.sum_range]
  rfl

variable [CompleteSpace H]

@[fun_prop]
theorem measurable_series (w : ℕ → H) : Measurable (series w) :=
  (StronglyMeasurable.limUnder fun k =>
    (measurable_partialSum w k).stronglyMeasurable).measurable

instance (w : ℕ → H) : IsProbabilityMeasure (seriesLaw w P) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_series w).aemeasurable).2 inferInstance



theorem exists_limit_partialSum (hP : MemLp id 2 P) (h0 : ∫ e, e ∂P = 0)
    (hv : Var[id; P] = 1) (hw : Summable fun j => ‖w j‖ ^ 2) :
    ∃ Θ : (ℕ → ℝ) → H, MemLp Θ 2 (Measure.infinitePi fun _ : ℕ => P) ∧
      ∫ e, Θ e ∂(Measure.infinitePi fun _ : ℕ => P) = 0 ∧
      (∀ᵐ e ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun k => ∑ j ∈ Finset.range k, e j • w j) atTop (𝓝 (Θ e))) ∧
      Tendsto (fun k => ∫ e, ‖∑ j ∈ Finset.range (k + 1), e j • w j - Θ e‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  set Q := Measure.infinitePi fun _ : ℕ => P with hQ
  have hmp (j : ℕ) : MeasurePreserving (fun e : ℕ → ℝ => e j) Q P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) j
  have hsm (j : ℕ) : StronglyMeasurable fun e : ℕ → ℝ => e j • w j := by
    refine Measurable.stronglyMeasurable ?_
    fun_prop
  have hLp (j : ℕ) : MemLp (fun e : ℕ → ℝ => e j • w j) 2 Q :=
    (ContinuousLinearMap.toSpanSingleton ℝ (w j)).comp_memLp' (hP.comp_measurePreserving (hmp j))
  have hmean (j : ℕ) : ∫ e, e j • w j ∂Q = 0 := by
    have h1 : ∫ e, e ∂(Q.map fun e => e j) = ∫ e : ℕ → ℝ, e j ∂Q :=
      integral_map (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
    rw [integral_smul_const, ← h1, (hmp j).map_eq, h0, zero_smul]
  have hsq (j : ℕ) : ∫ e, ‖e j • w j‖ ^ 2 ∂Q = ‖w j‖ ^ 2 := by
    have h1 : ∫ e, e ^ 2 ∂P = 1 := by
      rw [← hv, variance_of_integral_eq_zero aemeasurable_id h0]
      rfl
    have h2 : ∫ e, e ^ 2 ∂(Q.map fun e => e j) = ∫ e : ℕ → ℝ, e j ^ 2 ∂Q :=
      integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_mul_const, ← h2, (hmp j).map_eq, h1, one_mul]
  have hind : iIndepFun (fun (j : ℕ) (e : ℕ → ℝ) => e j • w j) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun j r => r • w j) fun j => by fun_prop
  have hM : Martingale (fun (k : ℕ) (e : ℕ → ℝ) => ∑ j ∈ Finset.range (k + 1), e j • w j)
      (Filtration.natural (fun (j : ℕ) (e : ℕ → ℝ) => e j • w j) hsm) Q := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun k => ?_) (fun k => ?_) fun k => ?_
    · exact Finset.stronglyMeasurable_fun_sum _ fun j hj =>
        (Filtration.stronglyAdapted_natural hsm j).mono
          ((Filtration.natural _ hsm).mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    · exact integrable_finsetSum _ fun j _ => (hLp j).integrable one_le_two
    · have h1 : ((fun e : ℕ → ℝ => ∑ j ∈ Finset.range (k + 1 + 1), e j • w j) -
          fun e : ℕ → ℝ => ∑ j ∈ Finset.range (k + 1), e j • w j) =
            fun e => e (k + 1) • w (k + 1) := by
        funext e
        rw [Pi.sub_apply, Finset.sum_range_succ _ (k + 1), add_sub_cancel_left]
      rw [h1]
      exact (hind.condExp_natural_ae_eq_of_lt hsm (Nat.lt_succ_self k)).trans
        (ae_of_all _ fun e => hmean (k + 1))
  have h2 (k : ℕ) : MemLp (fun e : ℕ → ℝ => ∑ j ∈ Finset.range (k + 1), e j • w j) 2 Q :=
    memLp_finsetSum _ fun j _ => hLp j
  have h3 (k : ℕ) : ∫ e, ‖∑ j ∈ Finset.range (k + 1), e j • w j‖ ^ 2 ∂Q =
      ∑ j ∈ Finset.range (k + 1), ‖w j‖ ^ 2 := by
    induction k with
    | zero => simpa using hsq 0
    | succ k ih =>
      have h4 := DirectPosterior.integral_norm_sq_sub hM h2 (Nat.le_succ k)
      simp only [Nat.succ_eq_add_one, Finset.sum_range_succ _ (k + 1), add_sub_cancel_left] at h4
      rw [hsq, ih] at h4
      simp only [Finset.sum_range_succ _ (k + 1)]
      linarith
  obtain ⟨Θ, -, h5, h6, h7, h8⟩ := DirectPosterior.exists_limit_of_bounded_sq hM h2
    (C := ∑' j, ‖w j‖ ^ 2) fun k => (h3 k).le.trans (hw.sum_le_tsum _ fun j _ => sq_nonneg _)
  refine ⟨Θ, h5, ?_, h7.mono fun e he => ?_, h8⟩
  · have h9 := integral_congr_ae (h6 0)
    rw [integral_condExp] at h9
    rw [← h9]
    simpa using hmean 0
  · exact (tendsto_add_atTop_iff_nat
      (f := fun k => ∑ j ∈ Finset.range k, e j • w j) 1).1 he

 
theorem ae_tendsto_series (hP : MemLp id 2 P) (h0 : ∫ e, e ∂P = 0) (hv : Var[id; P] = 1)
    (hw : Summable fun j => ‖w j‖ ^ 2) : ∀ᵐ e ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun k => ∑ j ∈ Finset.range k, e j • w j) atTop (𝓝 (series w e)) := by
  obtain ⟨Θ, -, -, h1, -⟩ := exists_limit_partialSum hP h0 hv hw
  exact h1.mono fun e he => tendsto_nhds_limUnder ⟨_, he⟩



theorem moments_seriesLaw (hP : MemLp id 2 P) (h0 : ∫ e, e ∂P = 0) (hv : Var[id; P] = 1)
    (hw : Summable fun j => ‖w j‖ ^ 2) : MemLp id 2 (seriesLaw w P) ∧
      ∫ y, y ∂(seriesLaw w P) = 0 ∧
      featureCovariance (seriesLaw w P) id = ∑' j, rankOne ℝ (w j) (w j) := by
  obtain ⟨Θ, h1, h2, h3, h4⟩ := exists_limit_partialSum hP h0 hv hw
  set Q := Measure.infinitePi fun _ : ℕ => P with hQ
  have hs := (measurable_series w).aemeasurable (μ := Q)
  have h5 : Θ =ᵐ[Q] series w := by
    filter_upwards [h3, ae_tendsto_series hP h0 hv hw] with e h6 h7
    exact tendsto_nhds_unique h6 h7
  have h6 : MemLp id 2 (seriesLaw w P) :=
    (memLp_map_measure_iff (by fun_prop) hs).2 ((memLp_congr_ae h5).1 h1)
  have h7 : ∫ y, y ∂(seriesLaw w P) = 0 := by
    rw [seriesLaw, integral_map hs (by fun_prop), ← integral_congr_ae h5, h2]
  refine ⟨h6, h7, featureCovariance_id_eq h6 (isPositive_tsum_rankOne hw) fun u => ?_⟩
  · have h8 : ∫ y, ⟪u, y⟫ ^ 2 ∂(seriesLaw w P) = ∫ e, ‖⟪u, Θ e⟫‖ ^ 2 ∂Q := by
      rw [seriesLaw, integral_map hs (by fun_prop)]
      refine integral_congr_ae (h5.mono fun e he => ?_)
      simp only [he, Real.norm_eq_abs, sq_abs]
    rw [variance_inner_of_mean_zero h6 h7, h8]
    have hLp (j : ℕ) : MemLp (fun e : ℕ → ℝ => e j • w j) 2 Q :=
      (ContinuousLinearMap.toSpanSingleton ℝ (w j)).comp_memLp' (hP.comp_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ => P) j))
    have hS (k : ℕ) : MemLp (fun e : ℕ → ℝ => ∑ j ∈ Finset.range k, e j • w j) 2 Q :=
      memLp_finsetSum _ fun j _ => hLp j
    have h9 (k : ℕ) : ∫ e, ‖⟪u, ∑ j ∈ Finset.range k, e j • w j⟫‖ ^ 2 ∂Q =
        ∑ j ∈ Finset.range k, ⟪u, w j⟫ ^ 2 := by
      have h10 : ∫ y, ⟪u, y⟫ ^ 2 ∂(Q.map fun e => ∑ j ∈ Finset.range k, e j • w j) =
          ∫ e, ⟪u, ∑ j ∈ Finset.range k, e j • w j⟫ ^ 2 ∂Q :=
        integral_map (measurable_partialSum w k).aemeasurable (by fun_prop)
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← h10, map_partialSum, integral_sq_inner_block _ hP h0 hv, Finset.sum_range]
    have hA (k : ℕ) : MemLp (fun e : ℕ → ℝ => ⟪u, ∑ j ∈ Finset.range (k + 1), e j • w j⟫) 2 Q :=
      (hS (k + 1)).const_inner (𝕜 := ℝ) u
    have hR (k : ℕ) : MemLp (fun e : ℕ → ℝ =>
        Θ e - ∑ j ∈ Finset.range (k + 1), e j • w j) 2 Q := h1.sub (hS (k + 1))
    have hD (k : ℕ) : MemLp (fun e : ℕ → ℝ =>
        ⟪u, Θ e - ∑ j ∈ Finset.range (k + 1), e j • w j⟫) 2 Q := (hR k).const_inner (𝕜 := ℝ) u
    have h11 := tendsto_integral_sq_norm_add (v := ⟪u, (∑' j, rankOne ℝ (w j) (w j)) u⟫)
      hA hD ?_ ?_
    · refine tendsto_nhds_unique ?_ h11
      simp only [← inner_add_right, add_sub_cancel]
      exact tendsto_const_nhds
    · simp only [h9]
      exact (hasSum_sq_inner hw u).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    · refine squeeze_zero (fun k => integral_nonneg fun e => by positivity) (fun k => ?_)
        (by simpa using h4.const_mul (‖u‖ ^ 2))
      have i1 : Integrable
          (fun e => ‖⟪u, Θ e - ∑ j ∈ Finset.range (k + 1), e j • w j⟫‖ ^ 2) Q :=
        (hD k).norm.integrable_sq
      have i2 : Integrable (fun e => ‖Θ e - ∑ j ∈ Finset.range (k + 1), e j • w j‖ ^ 2) Q :=
        (hR k).norm.integrable_sq
      simp only [norm_sub_rev _ (Θ _)]
      rw [← integral_const_mul]
      refine integral_mono i1 (i2.const_mul _) fun e => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2



theorem isNormalLaw_seriesLaw (hw : Summable fun j => ‖w j‖ ^ 2) :
    IsNormalLaw (seriesLaw w (gaussianReal 0 1)) 0 (∑' j, rankOne ℝ (w j) (w j)) := by
  intro u
  have hP : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hv : Var[id; gaussianReal 0 1] = 1 := by
    rw [variance_id_gaussianReal, NNReal.coe_one]
  have h1 := (hasSum_sq_inner hw u).tendsto_sum_nat
  rw [seriesLaw, Measure.map_map (by fun_prop) (measurable_series w), inner_zero_right]
  refine PrintedSteps.map_eq_gaussianReal_of_tendsto
    (X := fun k e => ⟪u, ∑ j ∈ Finset.range k, e j • w j⟫)
    (w := fun k => (∑ j ∈ Finset.range k, ⟪u, w j⟫ ^ 2).toNNReal)
    (fun k => measurable_const.inner (measurable_partialSum w k))
    (measurable_const.inner (measurable_series w)) ?_
    ((continuous_real_toNNReal.tendsto _).comp h1) fun k => ?_
  · filter_upwards [ae_tendsto_series hP integral_id_gaussianReal hv hw] with e he
    exact tendsto_const_nhds.inner he
  · have h2 := gaussian_block (fun i : Fin k => w i) u
    rw [← map_partialSum, Measure.map_map (by fun_prop) (measurable_partialSum w k)] at h2
    rw [Finset.sum_range, Real.toNNReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact h2

end Series

section Recursion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]



noncomputable def shape (V₀ : H →L[ℝ] H) (x : ℕ → H) : ℕ → H →L[ℝ] H
  | 0 => V₀
  | n + 1 => shape V₀ x n -
      gain (shape V₀ x n) (x n) • (shape V₀ x n ∘L rankOne ℝ (x n) (x n) ∘L shape V₀ x n)



noncomputable def estimate (β₀ : H) (V₀ : H →L[ℝ] H) (x : ℕ → H) : ∀ n, (Fin n → ℝ) → H
  | 0, _ => β₀
  | n + 1, y => estimate β₀ V₀ x n (fun i => y i.castSucc) +
      (gain (shape V₀ x n) (x n) * (y (Fin.last n) -
        ⟪x n, estimate β₀ V₀ x n fun i => y i.castSucc⟫)) • shape V₀ x n (x n)



noncomputable def stepWeight (V₀ : H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ) (n : ℕ) : H :=
  weight (shape V₀ x n) (x n) (s n)

variable {β₀ : H} {V₀ : H →L[ℝ] H} {x : ℕ → H}

 
theorem updates_shape (h0 : V₀.IsPositive) : Updates (shape V₀ x) x := by
  have h1 (V : H →L[ℝ] H) (hV : V.IsPositive) (z : H) :
      V ∘L rankOne ℝ z z ∘L V = rankOne ℝ (V z) (V z) := by
    ext u
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul]
    rw [hV.isSymmetric.apply_clm z u]
  have h2 (n : ℕ) : (shape V₀ x n).IsPositive := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [shape, h1 _ ih]
      exact update_positive ih _
  intro n
  rw [shape, h1 _ (h2 n)]

@[fun_prop]
theorem measurable_estimate [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (n : ℕ) : Measurable (estimate β₀ V₀ x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun y : Fin (n + 1) → ℝ => estimate β₀ V₀ x n fun i => y i.castSucc :=
      ih.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    exact h1.add ((((measurable_pi_apply _).sub (measurable_const.inner h1)).const_mul _).smul_const
      _)

end Recursion

section Design

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure ℝ}
  {V₀ : H →L[ℝ] H} {x : ℕ → H} {s : ℕ → ℝ} {C : H →L[ℝ] H} {σ : ℝ}






structure RegressionAssumptions (P : Measure ℝ) (V₀ : H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ)
    (C : H →L[ℝ] H) (σ : ℝ) : Prop where
  mean_eq_zero : ∫ e, e ∂P = 0
  second_moment : ∫ e, e ^ 2 ∂P = 1
  bounded_design : ∃ B, ∀ j, ‖x j‖ ≤ B
  start : PositiveDefinite V₀
  scale_pos : ∀ j, 0 < s j
  bounded_scale : ∃ D, ∀ j, s j ≤ D
  tendsto_scale : Tendsto s atTop (𝓝 σ)
  scale_limit_pos : 0 < σ
  tendsto_secondMoment : Tendsto (fun n : ℕ =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rankOne ℝ (x i) (x i)) atTop (𝓝 C)
  secondMoment_pos : PositiveDefinite C

 
noncomputable def tailCovariance (V₀ : H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ) (n : ℕ) : H →L[ℝ] H :=
  ∑' j : ℕ, rankOne ℝ (stepWeight V₀ x s (n + j)) (stepWeight V₀ x s (n + j))

namespace RegressionAssumptions

theorem memLp (h : RegressionAssumptions P V₀ x s C σ) : MemLp id 2 P := by
  have h1 : Integrable (fun e : ℝ => e ^ 2) P := by
    by_contra hn
    have h2 := h.second_moment
    rw [integral_undef hn] at h2
    exact zero_ne_one h2
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h1

theorem variance_eq_one (h : RegressionAssumptions P V₀ x s C σ) : Var[id; P] = 1 := by
  rw [variance_of_integral_eq_zero aemeasurable_id h.mean_eq_zero]
  exact h.second_moment

theorem isPositive_shape (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) :
    (shape V₀ x n).IsPositive :=
  (updates_shape h.start.isPositive).positive h.start.isPositive n

theorem abs_scale_le (h : RegressionAssumptions P V₀ x s C σ) : ∃ D, ∀ j, |s j| ≤ D := by
  obtain ⟨D, hD⟩ := h.bounded_scale
  exact ⟨D, fun j => by rw [abs_of_pos (h.scale_pos j)]; exact hD j⟩

variable [FiniteDimensional ℝ H]

 
theorem tendsto_smul_shape (h : RegressionAssumptions P V₀ x s C σ) :
    Tendsto (fun n : ℕ => (n : ℝ) • shape V₀ x n) atTop (𝓝 (Ring.inverse C)) :=
  (updates_shape h.start.isPositive).scaled_inverse h.start.isPositive
    (A := Ring.inverse V₀) (Ring.inverse_mul_cancel V₀ h.start.isUnit) h.secondMoment_pos.isUnit
      h.tendsto_secondMoment

theorem tendsto_shape (h : RegressionAssumptions P V₀ x s C σ) :
    Tendsto (shape V₀ x) atTop (𝓝 0) :=
  inverse_vanishes h.tendsto_smul_shape

 
theorem hasSum_inner_sq (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) (u : H) :
    HasSum (fun j : ℕ => ⟪u, stepWeight V₀ x s (n + j)⟫ ^ 2)
      (varianceTail (shape V₀ x) x s n u) := by
  obtain ⟨D, hD⟩ := h.abs_scale_le
  exact (updates_shape h.start.isPositive).hasSum_tail h.start.isPositive h.tendsto_shape hD u n

 
theorem summable_norm_sq (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) :
    Summable fun j : ℕ => ‖stepWeight V₀ x s (n + j)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ H
  refine (summable_sum fun i (_ : i ∈ Finset.univ) => (h.hasSum_inner_sq n (b i)).summable).congr
    fun j => ?_
  rw [← b.sum_sq_inner_right]

theorem hasSum_tailCovariance (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) :
    HasSum (fun j : ℕ => rankOne ℝ (stepWeight V₀ x s (n + j)) (stepWeight V₀ x s (n + j)))
      (tailCovariance V₀ x s n) :=
  hasSum_rankOne (h.summable_norm_sq n)

 
theorem inner_tailCovariance (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) (u : H) :
    ⟪u, tailCovariance V₀ x s n u⟫ = varianceTail (shape V₀ x) x s n u :=
  (hasSum_sq_inner (h.summable_norm_sq n) u).unique (h.hasSum_inner_sq n u)

theorem isPositive_tailCovariance (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) :
    (tailCovariance V₀ x s n).IsPositive :=
  isPositive_tsum_rankOne (h.summable_norm_sq n)

 
theorem sum_add_tailCovariance (h : RegressionAssumptions P V₀ x s C σ) (n k : ℕ) :
    ∑ i : Fin k, rankOne ℝ (stepWeight V₀ x s (n + i)) (stepWeight V₀ x s (n + i)) +
      tailCovariance V₀ x s (n + k) = tailCovariance V₀ x s n := by
  have h1 := (h.hasSum_tailCovariance n).summable.sum_add_tsum_nat_add k
  rw [Fin.sum_univ_eq_sum_range
    (fun j => rankOne ℝ (stepWeight V₀ x s (n + j)) (stepWeight V₀ x s (n + j)))]
  have h2 (j : ℕ) : n + (j + k) = n + k + j := by omega
  simp only [h2] at h1
  exact h1



theorem hasSum_tailCovariance_shape (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) :
    HasSum (fun j : ℕ => (s (n + j) ^ 2 * gain (shape V₀ x (n + j)) (x (n + j))) •
      (shape V₀ x (n + j) - shape V₀ x (n + j + 1))) (tailCovariance V₀ x s n) := by
  refine (h.hasSum_tailCovariance n).congr_fun fun j => ?_
  rw [updates_shape h.start.isPositive (n + j), sub_sub_cancel, stepWeight, weight, smul_smul]
  ext u
  simp only [smul_apply, rankOne_apply, real_inner_smul_left, smul_smul]
  congr 1
  ring



theorem tailCovariance_eq_of_conjugate (h : RegressionAssumptions P V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n : ℕ) :
    tailCovariance V₀ x s n = σ ^ 2 • shape V₀ x n := by
  refine eq_of_quadraticForms (h.isPositive_tailCovariance n)
    ((h.isPositive_shape n).smul_of_nonneg (sq_nonneg σ)) fun u => ?_
  have h1 := (updates_shape h.start.isPositive).hasSum_drop h.start.isPositive h.tendsto_shape u n
  rw [smul_apply, real_inner_smul_right]
  refine (hasSum_sq_inner (h.summable_norm_sq n) u).unique ((h1.mul_left (σ ^ 2)).congr_fun
    fun j => ?_)
  rw [stepWeight, (updates_shape h.start.isPositive).weight_sq, hs, div_mul_cancel₀]
  exact (gain_pos (h.isPositive_shape _) _).ne'

 
theorem tendsto_smul_tailCovariance (h : RegressionAssumptions P V₀ x s C σ) :
    Tendsto (fun n : ℕ => (n : ℝ) • tailCovariance V₀ x s n) atTop
      (𝓝 (σ ^ 2 • Ring.inverse C)) := by
  obtain ⟨D, hD⟩ := h.abs_scale_le
  obtain ⟨B, hB⟩ := h.bounded_design
  have hL := h.secondMoment_pos.inverse.smul (sq_pos_of_pos h.scale_limit_pos)
  refine tendsto_of_quadraticForms
    (fun n => (h.isPositive_tailCovariance n).smul_of_nonneg n.cast_nonneg) hL.isPositive
      fun u => ?_
  have h1 := ((updates_shape h.start.isPositive).fixed_design h.start.isPositive
    (A := Ring.inverse V₀) (Ring.inverse_mul_cancel V₀ h.start.isUnit) h.secondMoment_pos.isUnit
      h.tendsto_secondMoment hB hD h.tendsto_scale u).2
  simpa only [smul_apply, real_inner_smul_right, h.inner_tailCovariance] using h1

 
theorem positiveDefinite_limit (h : RegressionAssumptions P V₀ x s C σ) :
    PositiveDefinite (σ ^ 2 • Ring.inverse C) :=
  h.secondMoment_pos.inverse.smul (sq_pos_of_pos h.scale_limit_pos)



theorem tendsto_smul_sub_tailCovariance (h : RegressionAssumptions P V₀ x s C σ) {n N : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hN : Tendsto (fun i => (N i : ℝ) / n i) atTop (𝓝 r)) :
    Tendsto (fun i => (n i : ℝ) • (tailCovariance V₀ x s (n i) - tailCovariance V₀ x s (N i)))
      atTop (𝓝 ((1 - r⁻¹) • (σ ^ 2 • Ring.inverse C))) := by
  refine (scaled_difference h.tendsto_smul_tailCovariance hn (zero_lt_one.trans hr)
    (tendsto_ratio_sub hn hr hN)).congr' ?_
  filter_upwards [eventually_lt_of_ratio hn hr hN] with i hi
  rw [Nat.add_sub_cancel' hi.le]

 
theorem conjugate_scales (h : RegressionAssumptions P V₀ x s C σ) :
    RegressionAssumptions P V₀ x (fun j => σ / √(gain (shape V₀ x j) (x j))) C σ ∧
      ∀ j, (σ / √(gain (shape V₀ x j) (x j))) ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j) := by
  have h1 (j : ℕ) : 0 < gain (shape V₀ x j) (x j) := gain_pos (h.isPositive_shape j) (x j)
  obtain ⟨B, hB⟩ := h.bounded_design
  have h2 : Tendsto (fun j => σ / √(gain (shape V₀ x j) (x j))) atTop (𝓝 σ) := by
    have h3 := (gain_limit h.tendsto_shape hB).sqrt
    rw [Real.sqrt_one] at h3
    have h4 := (tendsto_const_nhds (x := σ)).div h3 one_ne_zero
    rwa [div_one] at h4
  obtain ⟨D, hD⟩ := h2.bddAbove_range
  refine ⟨⟨h.mean_eq_zero, h.second_moment, h.bounded_design, h.start,
    fun j => div_pos h.scale_limit_pos (Real.sqrt_pos.2 (h1 j)), ⟨D, fun j => hD ⟨j, rfl⟩⟩, h2,
      h.scale_limit_pos, h.tendsto_secondMoment, h.secondMoment_pos⟩, fun j => ?_⟩
  rw [div_pow, Real.sq_sqrt (h1 j).le]

end RegressionAssumptions



theorem regressionAssumptions_intercept (h0 : ∫ e, e ∂P = 0) (h2 : ∫ e, e ^ 2 ∂P = 1) {v σ : ℝ}
    (hv : 0 < v) (hσ : 0 < σ) :
    RegressionAssumptions P (v • (1 : ℝ →L[ℝ] ℝ)) (fun _ => 1) (fun _ => σ) 1 σ := by
  have h1 : PositiveDefinite (1 : ℝ →L[ℝ] ℝ) :=
    ⟨fun _ _ => rfl, fun u hu => real_inner_self_pos.2 hu⟩
  have h3 : rankOne ℝ (1 : ℝ) (1 : ℝ) = 1 := by
    ext
    simp
  refine ⟨h0, h2, ⟨1, fun _ => by simp⟩, h1.smul hv, fun _ => hσ, ⟨σ, fun _ => le_rfl⟩,
    tendsto_const_nhds, hσ, tendsto_const_nhds.congr' ?_, h1⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Finset.sum_const, Finset.card_range, h3, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn', one_smul]

end Design

section Tail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {P : Measure ℝ} {V₀ : H →L[ℝ] H} {x : ℕ → H}
  {s : ℕ → ℝ} {C : H →L[ℝ] H} {σ : ℝ}

 
noncomputable def stoppedLaw (P : Measure ℝ) (V₀ : H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ)
    (n k : ℕ) : Measure H :=
  blockLaw (fun i : Fin k => stepWeight V₀ x s (n + i)) P

 
noncomputable def tailLaw (P : Measure ℝ) (V₀ : H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ) (n : ℕ) :
    Measure H :=
  seriesLaw (fun j => stepWeight V₀ x s (n + j)) P

variable [IsProbabilityMeasure P]

instance (n k : ℕ) : IsProbabilityMeasure (stoppedLaw P V₀ x s n k) :=
  block_probability _ P

theorem map_sum_stepWeight (n k : ℕ) : (Measure.infinitePi fun _ : ℕ => P).map
    (fun e => ∑ j ∈ Finset.range k, e j • stepWeight V₀ x s (n + j)) = stoppedLaw P V₀ x s n k :=
  map_partialSum _ k

variable [FiniteDimensional ℝ H]

instance (n : ℕ) : IsProbabilityMeasure (tailLaw P V₀ x s n) := by
  unfold tailLaw
  infer_instance

namespace RegressionAssumptions



theorem moments_stoppedLaw (h : RegressionAssumptions P V₀ x s C σ) (n k : ℕ) :
    MemLp id 2 (stoppedLaw P V₀ x s n k) ∧ ∫ b, b ∂(stoppedLaw P V₀ x s n k) = 0 ∧
      featureCovariance (stoppedLaw P V₀ x s n k) id =
        tailCovariance V₀ x s n - tailCovariance V₀ x s (n + k) :=
  ⟨memLp_block _ h.memLp, integral_block _ h.memLp h.mean_eq_zero, by
    rw [stoppedLaw, featureCovariance_block _ h.memLp h.variance_eq_one,
      ← h.sum_add_tailCovariance n k, add_sub_cancel_right]⟩

 
theorem moments_tailLaw (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ) :
    MemLp id 2 (tailLaw P V₀ x s n) ∧ ∫ b, b ∂(tailLaw P V₀ x s n) = 0 ∧
      featureCovariance (tailLaw P V₀ x s n) id = tailCovariance V₀ x s n :=
  moments_seriesLaw h.memLp h.mean_eq_zero h.variance_eq_one (h.summable_norm_sq n)

variable {G : Measure H}




theorem moments_completedLaw (h : RegressionAssumptions P V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n k : ℕ)
    (hG : IsNormalLaw G 0 (σ ^ 2 • shape V₀ x (n + k))) :
    MemLp id 2 (stoppedLaw P V₀ x s n k ∗ G) ∧ ∫ b, b ∂(stoppedLaw P V₀ x s n k ∗ G) = 0 ∧
      featureCovariance (stoppedLaw P V₀ x s n k ∗ G) id = σ ^ 2 • shape V₀ x n := by
  have hp := hG.isProbabilityMeasure
  obtain ⟨h1, h2, h3⟩ := h.moments_stoppedLaw n k
  obtain ⟨h4, h5, h6⟩ := hG.moments ((h.isPositive_shape _).smul_of_nonneg (sq_nonneg σ))
  obtain ⟨h7, h8, h9⟩ := moments_conv h1 h4
  refine ⟨h7, by rw [h8, h2, h5, add_zero], ?_⟩
  rw [h9, h3, h6, h.tailCovariance_eq_of_conjugate hs, h.tailCovariance_eq_of_conjugate hs,
    sub_add_cancel]

 
theorem isNormalLaw_tailLaw (h : RegressionAssumptions (gaussianReal 0 1) V₀ x s C σ) (n : ℕ) :
    IsNormalLaw (tailLaw (gaussianReal 0 1) V₀ x s n) 0 (tailCovariance V₀ x s n) :=
  isNormalLaw_seriesLaw (h.summable_norm_sq n)



theorem isNormalLaw_completedLaw (h : RegressionAssumptions (gaussianReal 0 1) V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n k : ℕ)
    (hG : IsNormalLaw G 0 (σ ^ 2 • shape V₀ x (n + k))) :
    IsNormalLaw (stoppedLaw (gaussianReal 0 1) V₀ x s n k ∗ G) 0 (σ ^ 2 • shape V₀ x n) := by
  have h1 := isNormalLaw_block fun i : Fin k => stepWeight V₀ x s (n + i)
  have h2 := h1.conv hG (isPositive_sum_rankOne _)
    ((h.isPositive_shape _).smul_of_nonneg (sq_nonneg σ))
  rwa [← h.tailCovariance_eq_of_conjugate hs, h.sum_add_tailCovariance,
    h.tailCovariance_eq_of_conjugate hs, add_zero] at h2



theorem completedLaw_eq_tailLaw (h : RegressionAssumptions (gaussianReal 0 1) V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n k : ℕ)
    (hG : IsNormalLaw G 0 (σ ^ 2 • shape V₀ x (n + k))) :
    stoppedLaw (gaussianReal 0 1) V₀ x s n k ∗ G = tailLaw (gaussianReal 0 1) V₀ x s n := by
  have h1 := h.isNormalLaw_tailLaw n
  rw [h.tailCovariance_eq_of_conjugate hs] at h1
  exact (h.isNormalLaw_completedLaw hs n k hG).unique h1

end RegressionAssumptions

end Tail

section Path

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {β₀ : H}
  {V₀ : H →L[ℝ] H} {x : ℕ → H} {s : ℕ → ℝ} {Y : ℕ → Ω → ℝ}

 
noncomputable def pathEstimate (β₀ : H) (V₀ : H →L[ℝ] H) (x : ℕ → H) (Y : ℕ → Ω → ℝ) (m : ℕ)
    (ω : Ω) : H :=
  estimate β₀ V₀ x m (firstObservations Y m ω)

 
noncomputable def innovation (β₀ : H) (V₀ : H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ) (Y : ℕ → Ω → ℝ)
    (m : ℕ) (ω : Ω) : ℝ :=
  (Y m ω - ⟪x m, pathEstimate β₀ V₀ x Y m ω⟫) / s m

 
theorem pathEstimate_succ_eq (m : ℕ) (ω : Ω) : pathEstimate β₀ V₀ x Y (m + 1) ω =
    pathEstimate β₀ V₀ x Y m ω + (gain (shape V₀ x m) (x m) *
      (Y m ω - ⟪x m, pathEstimate β₀ V₀ x Y m ω⟫)) • shape V₀ x m (x m) := rfl



theorem pathEstimate_succ {m : ℕ} (hs : s m ≠ 0) (ω : Ω) : pathEstimate β₀ V₀ x Y (m + 1) ω =
    pathEstimate β₀ V₀ x Y m ω + innovation β₀ V₀ x s Y m ω • stepWeight V₀ x s m := by
  rw [pathEstimate_succ_eq, stepWeight, weight, smul_smul, innovation]
  congr 2
  field_simp

 
theorem pathEstimate_add (hs : ∀ j, s j ≠ 0) (n k : ℕ) (ω : Ω) :
    pathEstimate β₀ V₀ x Y (n + k) ω = pathEstimate β₀ V₀ x Y n ω +
      ∑ j ∈ Finset.range k, innovation β₀ V₀ x s Y (n + j) ω • stepWeight V₀ x s (n + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pathEstimate_succ (hs (n + k)), ih, Finset.sum_range_succ, add_assoc]

end Path

section Model

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {P : Measure ℝ} {β₀ : H} {V₀ : H →L[ℝ] H} {x : ℕ → H} {s : ℕ → ℝ} {C : H →L[ℝ] H} {σ : ℝ}
  {n : ℕ} {Y : ℕ → Ω → ℝ}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [BorelSpace H]
  [SecondCountableTopology H] in


theorem hasCondDistrib_prodMk_const [IsProbabilityMeasure μ] {F K : Type*} [MeasurableSpace F]
    [MeasurableSpace K] {L : Measure H} [IsProbabilityMeasure L] {G : Measure K}
    [IsProbabilityMeasure G] {Z : Ω → F} {W : Ω → H} {T : Ω → K}
    (h1 : HasCondDistrib W Z (Kernel.const _ L) μ)
    (h2 : HasCondDistrib T (fun ω => (Z ω, W ω)) (Kernel.const _ G) μ) :
    HasCondDistrib (fun ω => (W ω, T ω)) Z (Kernel.const _ (L.prod G)) μ where
  aemeasurable := h1.aemeasurable_fst.prodMk (h1.aemeasurable_snd.prodMk h2.aemeasurable_snd)
  map_eq := by
    have h3 := h2.map_eq
    rw [h1.map_eq, Measure.compProd_const, Measure.compProd_const] at h3
    rw [Measure.compProd_const, ← Measure.prodAssoc_prod, ← h3,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) h2.aemeasurable]
    rfl



noncomputable def regressionKernel (P : Measure ℝ) [SFinite P] (β₀ : H) (V₀ : H →L[ℝ] H)
    (x : ℕ → H) (s : ℕ → ℝ) (m : ℕ) : Kernel (Fin m → ℝ) ℝ :=
  locationScale P (c := fun y => ⟪x m, estimate β₀ V₀ x m y⟫) (s := fun _ => s m)
    (measurable_const.inner (measurable_estimate m)) measurable_const

theorem regressionKernel_apply [SFinite P] (m : ℕ) (y : Fin m → ℝ) :
    regressionKernel P β₀ V₀ x s m y =
      P.map fun e => ⟪x m, estimate β₀ V₀ x m y⟫ + s m * e := rfl




structure RegressionModel (μ : Measure Ω) (P : Measure ℝ) [SFinite P] (β₀ : H) (V₀ : H →L[ℝ] H)
    (x : ℕ → H) (s : ℕ → ℝ) (n : ℕ) (Y : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ m, Measurable (Y m)
  draws : ∀ m, n ≤ m →
    HasCondDistrib (Y m) (firstObservations Y m) (regressionKernel P β₀ V₀ x s m) μ

theorem measurable_estimate_add (β₀ : H) (V₀ : H →L[ℝ] H) (x : ℕ → H) (n : ℕ) :
    Measurable fun p : (Fin n → ℝ) × H => estimate β₀ V₀ x n p.1 + p.2 :=
  ((measurable_estimate n).comp measurable_fst).add measurable_snd

 
noncomputable def aroundEstimate (β₀ : H) (V₀ : H →L[ℝ] H) (x : ℕ → H) (n : ℕ) (L : Measure H)
    [SFinite L] : Kernel (Fin n → ℝ) H :=
  DriftConvergence.responseKernel L (measurable_estimate_add β₀ V₀ x n)

theorem aroundEstimate_apply (L : Measure H) [SFinite L] (y : Fin n → ℝ) :
    aroundEstimate β₀ V₀ x n L y = L.map fun b => estimate β₀ V₀ x n y + b := rfl

theorem aroundEstimate_congr {L L' : Measure H} [SFinite L] [SFinite L'] (h : L = L') :
    aroundEstimate β₀ V₀ x n L = aroundEstimate β₀ V₀ x n L' := by
  subst h
  rfl

 
theorem moments_aroundEstimate [CompleteSpace H] {L : Measure H} [IsProbabilityMeasure L]
    (hL : MemLp id 2 L) (h0 : ∫ b, b ∂L = 0) (y : Fin n → ℝ) :
    MemLp id 2 (aroundEstimate β₀ V₀ x n L y) ∧
      ∫ b, b ∂(aroundEstimate β₀ V₀ x n L y) = estimate β₀ V₀ x n y ∧
      featureCovariance (aroundEstimate β₀ V₀ x n L y) id = featureCovariance L id := by
  rw [aroundEstimate_apply]
  refine ⟨(memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((memLp_const _).add hL), ?_,
    featureCovariance_map_const_add _⟩
  rw [integral_map_const_add hL, h0, add_zero]

theorem IsNormalLaw.aroundEstimate {L : Measure H} [SFinite L] {T : H →L[ℝ] H}
    (h : IsNormalLaw L 0 T) (y : Fin n → ℝ) :
    IsNormalLaw (aroundEstimate β₀ V₀ x n L y) (estimate β₀ V₀ x n y) T := by
  have h1 := h.map_const_add (estimate β₀ V₀ x n y)
  rwa [add_zero] at h1

namespace RegressionModel

 
theorem mono [SFinite P] (h : RegressionModel μ P β₀ V₀ x s n Y) {m : ℕ} (hm : n ≤ m) :
    RegressionModel μ P β₀ V₀ x s m Y :=
  ⟨h.measurable, fun l hl => h.draws l (hm.trans hl)⟩

theorem locationScaleModel [SFinite P] (h : RegressionModel μ P β₀ V₀ x s n Y)
    (hs : ∀ j, 0 < s j) : LocationScaleModel μ P (fun m y => ⟪x m, estimate β₀ V₀ x m y⟫)
      (fun m _ => s m) n Y where
  measurable := h.measurable
  measurable_location m := measurable_const.inner (measurable_estimate m)
  measurable_scale _ := measurable_const
  scale_pos m _ := hs m
  draws := h.draws

theorem measurable_pathEstimate [SFinite P] (h : RegressionModel μ P β₀ V₀ x s n Y) (m : ℕ) :
    Measurable (pathEstimate β₀ V₀ x Y m) :=
  (measurable_estimate m).comp (measurable_firstObservations h.measurable m)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P]



theorem hasCondDistrib_innovations (h : RegressionModel μ P β₀ V₀ x s n Y) (hs : ∀ j, 0 < s j) :
    HasCondDistrib (fun ω j => innovation β₀ V₀ x s Y (n + j) ω) (firstObservations Y n)
      (Kernel.const _ (Measure.infinitePi fun _ : ℕ => P)) μ :=
  (h.locationScaleModel hs).hasCondDistrib_residuals

 
theorem iIndepFun_innovation (h : RegressionModel μ P β₀ V₀ x s n Y) (hs : ∀ j, 0 < s j) :
    iIndepFun (fun j => innovation β₀ V₀ x s Y (n + j)) μ :=
  (h.locationScaleModel hs).iIndepFun_residual

 
theorem map_innovation (h : RegressionModel μ P β₀ V₀ x s n Y) (hs : ∀ j, 0 < s j) {m : ℕ}
    (hm : n ≤ m) : μ.map (innovation β₀ V₀ x s Y m) = P := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (h.locationScaleModel hs).map_residual j

 
theorem indepFun_innovations (h : RegressionModel μ P β₀ V₀ x s n Y) (hs : ∀ j, 0 < s j) :
    IndepFun (firstObservations Y n) (fun ω j => innovation β₀ V₀ x s Y (n + j) ω) μ :=
  (h.locationScaleModel hs).indepFun_residuals

 
theorem hasCondDistrib_add_function (h : RegressionModel μ P β₀ V₀ x s n Y) (hs : ∀ j, 0 < s j)
    {Ψ : (ℕ → ℝ) → H} (hΨ : Measurable Ψ) :
    HasCondDistrib (fun ω => pathEstimate β₀ V₀ x Y n ω +
      Ψ fun j => innovation β₀ V₀ x s Y (n + j) ω) (firstObservations Y n)
        (aroundEstimate β₀ V₀ x n ((Measure.infinitePi fun _ : ℕ => P).map Ψ)) μ := by
  have hp : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => P).map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  have h1 := (h.hasCondDistrib_innovations hs).comp_left hΨ
  rw [Kernel.map_const _ hΨ] at h1
  exact DriftConvergence.hasCondDistrib_response ((Measure.infinitePi fun _ : ℕ => P).map Ψ)
    (measurable_estimate_add β₀ V₀ x n) h1




theorem hasCondDistrib_pathEstimate (h : RegressionModel μ P β₀ V₀ x s n Y) (hs : ∀ j, 0 < s j)
    (k : ℕ) : HasCondDistrib (pathEstimate β₀ V₀ x Y (n + k)) (firstObservations Y n)
      (aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k)) μ := by
  have h1 := h.hasCondDistrib_add_function hs
    (measurable_partialSum (fun j => stepWeight V₀ x s (n + j)) k)
  have h2 : pathEstimate β₀ V₀ x Y (n + k) = fun ω => pathEstimate β₀ V₀ x Y n ω +
      ∑ j ∈ Finset.range k, innovation β₀ V₀ x s Y (n + j) ω • stepWeight V₀ x s (n + j) :=
    funext fun ω => pathEstimate_add (fun j => (hs j).ne') n k ω
  have hp : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => P).map fun e =>
      ∑ j ∈ Finset.range k, e j • stepWeight V₀ x s (n + j)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_partialSum _ k).aemeasurable).2 inferInstance
  rw [h2, ← aroundEstimate_congr (map_sum_stepWeight n k)]
  exact h1




theorem hasCondDistrib_add_independent (h : RegressionModel μ P β₀ V₀ x s n Y)
    (hs : ∀ j, 0 < s j) (k : ℕ) {G : Measure H} [IsProbabilityMeasure G] {T : Ω → H}
    (hT : HasCondDistrib T (firstObservations Y (n + k)) (Kernel.const _ G) μ) :
    HasCondDistrib (fun ω => pathEstimate β₀ V₀ x Y (n + k) ω + T ω) (firstObservations Y n)
      (aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k ∗ G)) μ := by
  let W : Ω → H := fun ω =>
    ∑ j ∈ Finset.range k, innovation β₀ V₀ x s Y (n + j) ω • stepWeight V₀ x s (n + j)
  have hW (ω : Ω) : pathEstimate β₀ V₀ x Y (n + k) ω = pathEstimate β₀ V₀ x Y n ω + W ω :=
    pathEstimate_add (fun j => (hs j).ne') n k ω
  have h1 : HasCondDistrib W (firstObservations Y n)
      (Kernel.const _ (stoppedLaw P V₀ x s n k)) μ := by
    have h2 := (h.hasCondDistrib_innovations hs).comp_left
      (measurable_partialSum (fun j => stepWeight V₀ x s (n + j)) k)
    rwa [Kernel.map_const _ (measurable_partialSum _ k), map_sum_stepWeight] at h2
  let f : (Fin (n + k) → ℝ) → (Fin n → ℝ) × H := fun y => (fun i => y (Fin.castAdd k i),
    estimate β₀ V₀ x (n + k) y - estimate β₀ V₀ x n fun i => y (Fin.castAdd k i))
  have h3 : Measurable fun (y : Fin (n + k) → ℝ) (i : Fin n) => y (Fin.castAdd k i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hf : Measurable f :=
    h3.prodMk ((measurable_estimate _).sub ((measurable_estimate n).comp h3))
  have h4 : f ∘ firstObservations Y (n + k) = fun ω => (firstObservations Y n ω, W ω) :=
    funext fun ω => Prod.ext rfl (sub_eq_of_eq_add' (hW ω))
  have h5 : HasCondDistrib T (f ∘ firstObservations Y (n + k)) (Kernel.const _ G) μ :=
    HasCondDistrib.comp_right (hf := hf) hT
  rw [h4] at h5
  have h6 := (hasCondDistrib_prodMk_const h1 h5).comp_left
    (measurable_fst.add measurable_snd : Measurable fun p : H × H => p.1 + p.2)
  rw [Kernel.map_const _ (measurable_fst.add measurable_snd)] at h6
  have h7 := DriftConvergence.hasCondDistrib_response (stoppedLaw P V₀ x s n k ∗ G)
    (measurable_estimate_add β₀ V₀ x n) h6
  refine HasLaw.congr h7 (ae_of_all _ fun ω => Prod.ext rfl ?_)
  change pathEstimate β₀ V₀ x Y (n + k) ω + T ω = pathEstimate β₀ V₀ x Y n ω + (W ω + T ω)
  rw [hW, add_assoc]

section Limit

variable [FiniteDimensional ℝ H]



theorem ae_tendsto_pathEstimate (h : RegressionModel μ P β₀ V₀ x s n Y)
    (ha : RegressionAssumptions P V₀ x s C σ) : ∀ᵐ ω ∂μ,
      Tendsto (fun N => pathEstimate β₀ V₀ x Y N ω) atTop
        (𝓝 (pathEstimate β₀ V₀ x Y n ω + series (fun j => stepWeight V₀ x s (n + j))
          fun j => innovation β₀ V₀ x s Y (n + j) ω)) := by
  have h1 := (h.hasCondDistrib_innovations ha.scale_pos).hasLaw_of_const
  have h2 := ae_tendsto_series ha.memLp ha.mean_eq_zero ha.variance_eq_one (ha.summable_norm_sq n)
  rw [← h1.map_eq] at h2
  filter_upwards [ae_of_ae_map h1.aemeasurable h2] with ω hω
  refine (tendsto_add_atTop_iff_nat n).1 ((hω.const_add (pathEstimate β₀ V₀ x Y n ω)).congr
    fun k => ?_)
  rw [Nat.add_comm k n, pathEstimate_add (fun j => (ha.scale_pos j).ne') n k ω]

 
theorem exists_limit (h : RegressionModel μ P β₀ V₀ x s n Y)
    (ha : RegressionAssumptions P V₀ x s C σ) : ∃ B : Ω → H, Measurable B ∧
      ∀ᵐ ω ∂μ, Tendsto (fun N => pathEstimate β₀ V₀ x Y N ω) atTop (𝓝 (B ω)) :=
  ⟨_, (h.measurable_pathEstimate n).add ((measurable_series _).comp (measurable_pi_iff.2
    fun j => (h.locationScaleModel ha.scale_pos).measurable_residual (n + j))),
      h.ae_tendsto_pathEstimate ha⟩



theorem hasCondDistrib_limit (h : RegressionModel μ P β₀ V₀ x s n Y)
    (ha : RegressionAssumptions P V₀ x s C σ) {B : Ω → H}
    (hB : ∀ᵐ ω ∂μ, Tendsto (fun N => pathEstimate β₀ V₀ x Y N ω) atTop (𝓝 (B ω))) {m : ℕ}
    (hm : n ≤ m) : HasCondDistrib B (firstObservations Y m)
      (aroundEstimate β₀ V₀ x m (tailLaw P V₀ x s m)) μ := by
  have h1 := (h.mono hm).hasCondDistrib_add_function ha.scale_pos
    (measurable_series fun j => stepWeight V₀ x s (m + j))
  refine HasLaw.congr h1 ?_
  filter_upwards [hB, (h.mono hm).ae_tendsto_pathEstimate ha] with ω h2 h3
  exact Prod.ext rfl (tendsto_nhds_unique h2 h3)

end Limit

end RegressionModel

section Histories

variable [FiniteDimensional ℝ H] [IsProbabilityMeasure P] {G : Measure H}

namespace RegressionAssumptions



theorem conditional_moments (h : RegressionAssumptions P V₀ x s C σ) (n k : ℕ) (y : Fin n → ℝ) :
    MemLp id 2 (aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k) y) ∧
      ∫ b, b ∂(aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k) y) = estimate β₀ V₀ x n y ∧
      featureCovariance (aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k) y) id =
        tailCovariance V₀ x s n - tailCovariance V₀ x s (n + k) := by
  obtain ⟨h1, h2, h3⟩ := h.moments_stoppedLaw n k
  obtain ⟨h4, h5, h6⟩ := moments_aroundEstimate (β₀ := β₀) (V₀ := V₀) (x := x) h1 h2 y
  exact ⟨h4, h5, h6.trans h3⟩

 
theorem conditional_moments_limit (h : RegressionAssumptions P V₀ x s C σ) (n : ℕ)
    (y : Fin n → ℝ) : MemLp id 2 (aroundEstimate β₀ V₀ x n (tailLaw P V₀ x s n) y) ∧
      ∫ b, b ∂(aroundEstimate β₀ V₀ x n (tailLaw P V₀ x s n) y) = estimate β₀ V₀ x n y ∧
      featureCovariance (aroundEstimate β₀ V₀ x n (tailLaw P V₀ x s n) y) id =
        tailCovariance V₀ x s n := by
  obtain ⟨h1, h2, h3⟩ := h.moments_tailLaw n
  obtain ⟨h4, h5, h6⟩ := moments_aroundEstimate (β₀ := β₀) (V₀ := V₀) (x := x) h1 h2 y
  exact ⟨h4, h5, h6.trans h3⟩




theorem tendsto_smul_conditional_covariance (h : RegressionAssumptions P V₀ x s C σ)
    {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hN : Tendsto (fun i => (N i : ℝ) / n i) atTop (𝓝 r)) (y : ∀ i, Fin (n i) → ℝ) :
    Tendsto (fun i => (n i : ℝ) • featureCovariance (aroundEstimate β₀ V₀ x (n i)
      (stoppedLaw P V₀ x s (n i) (N i - n i)) (y i)) id) atTop
        (𝓝 ((1 - r⁻¹) • (σ ^ 2 • Ring.inverse C))) := by
  refine (h.tendsto_smul_sub_tailCovariance hn hr hN).congr' ?_
  filter_upwards [eventually_lt_of_ratio hn hr hN] with i hi
  rw [(h.conditional_moments (n i) (N i - n i) (y i)).2.2, Nat.add_sub_cancel' hi.le]




theorem conditional_moments_completed (h : RegressionAssumptions P V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n k : ℕ)
    (hG : IsNormalLaw G 0 (σ ^ 2 • shape V₀ x (n + k))) [IsProbabilityMeasure G]
    (y : Fin n → ℝ) :
    MemLp id 2 (aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k ∗ G) y) ∧
      ∫ b, b ∂(aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k ∗ G) y) = estimate β₀ V₀ x n y ∧
      featureCovariance (aroundEstimate β₀ V₀ x n (stoppedLaw P V₀ x s n k ∗ G) y) id =
        σ ^ 2 • shape V₀ x n := by
  obtain ⟨h1, h2, h3⟩ := h.moments_completedLaw hs n k hG
  obtain ⟨h4, h5, h6⟩ := moments_aroundEstimate (β₀ := β₀) (V₀ := V₀) (x := x) h1 h2 y
  exact ⟨h4, h5, h6.trans h3⟩

 
theorem conditional_law_limit (h : RegressionAssumptions (gaussianReal 0 1) V₀ x s C σ) (n : ℕ)
    (y : Fin n → ℝ) : IsNormalLaw (aroundEstimate β₀ V₀ x n (tailLaw (gaussianReal 0 1) V₀ x s n) y)
      (estimate β₀ V₀ x n y) (tailCovariance V₀ x s n) :=
  (h.isNormalLaw_tailLaw n).aroundEstimate y



theorem conditional_law_limit_conjugate
    (h : RegressionAssumptions (gaussianReal 0 1) V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n : ℕ) (y : Fin n → ℝ) :
    IsNormalLaw (aroundEstimate β₀ V₀ x n (tailLaw (gaussianReal 0 1) V₀ x s n) y)
      (estimate β₀ V₀ x n y) (σ ^ 2 • shape V₀ x n) := by
  rw [← h.tailCovariance_eq_of_conjugate hs]
  exact h.conditional_law_limit n y



theorem conditional_law_completed (h : RegressionAssumptions (gaussianReal 0 1) V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n k : ℕ)
    (hG : IsNormalLaw G 0 (σ ^ 2 • shape V₀ x (n + k))) [IsProbabilityMeasure G]
    (y : Fin n → ℝ) :
    IsNormalLaw (aroundEstimate β₀ V₀ x n (stoppedLaw (gaussianReal 0 1) V₀ x s n k ∗ G) y)
      (estimate β₀ V₀ x n y) (σ ^ 2 • shape V₀ x n) :=
  (h.isNormalLaw_completedLaw hs n k hG).aroundEstimate y

 
theorem conditional_law_completed_eq (h : RegressionAssumptions (gaussianReal 0 1) V₀ x s C σ)
    (hs : ∀ j, s j ^ 2 = σ ^ 2 / gain (shape V₀ x j) (x j)) (n k : ℕ)
    (hG : IsNormalLaw G 0 (σ ^ 2 • shape V₀ x (n + k))) [IsProbabilityMeasure G] :
    aroundEstimate β₀ V₀ x n (stoppedLaw (gaussianReal 0 1) V₀ x s n k ∗ G) =
      aroundEstimate β₀ V₀ x n (tailLaw (gaussianReal 0 1) V₀ x s n) :=
  aroundEstimate_congr (h.completedLaw_eq_tailLaw hs n k hG)

end RegressionAssumptions

end Histories

section Existence

variable [IsProbabilityMeasure P]




theorem exists_regressionModel (hs : ∀ j, 0 < s j) (n : ℕ) (Q : Measure (Fin n → ℝ))
    [IsProbabilityMeasure Q] : ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      RegressionModel μ P β₀ V₀ x s n (fun m ω => ω m) ∧ μ.map (samplePrefix n) = Q := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_locationScaleModel (P := P)
    (c := fun m y => ⟪x m, estimate β₀ V₀ x m y⟫) (s := fun m _ => s m)
    (fun m => measurable_const.inner (measurable_estimate m)) (fun _ => measurable_const)
    (fun m _ => hs m) n Q
  exact ⟨μ, h1, ⟨h2.measurable, h2.draws⟩, h3⟩



theorem RegressionModel.prod [IsProbabilityMeasure μ] (h : RegressionModel μ P β₀ V₀ x s n Y)
    (G : Measure H) [IsProbabilityMeasure G] (N : ℕ) :
    RegressionModel (μ.prod G) P β₀ V₀ x s n (fun m ω => Y m ω.1) ∧
      HasCondDistrib (fun ω : Ω × H => ω.2) (firstObservations (fun m ω => Y m ω.1) N)
        (Kernel.const _ G) (μ.prod G) := by
  have h1 : HasLaw (Prod.fst : Ω × H → Ω) μ (μ.prod G) :=
    ⟨by fun_prop, by simp⟩
  have h2 (m : ℕ) : (μ.prod G).map (firstObservations (fun m ω => Y m ω.1) m) =
      μ.map (firstObservations Y m) := by
    rw [← h1.map_eq, Measure.map_map (measurable_firstObservations h.measurable m) (by fun_prop),
      h1.map_eq]
    rfl
  refine ⟨⟨fun m => (h.measurable m).comp measurable_fst, fun m hm => ?_⟩, ?_⟩
  · have h3 := (h.draws m hm).comp h1
    rw [← h2 m] at h3
    exact h3
  · have h4 := measurable_firstObservations h.measurable N
    refine ⟨((h4.comp measurable_fst).prodMk measurable_snd).aemeasurable, ?_⟩
    rw [h2, Measure.compProd_const]
    have h5 := Measure.map_prod_map μ G h4 (measurable_id (α := H))
    rw [Measure.map_id] at h5
    exact h5.symm

end Existence

end Model

end CovarianceLoss.CitedRecursions
