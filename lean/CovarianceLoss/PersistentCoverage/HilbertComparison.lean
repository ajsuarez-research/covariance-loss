import CovarianceLoss.BasisVariance
import CovarianceLoss.PersistentCoverage.BallShift
import Mathlib.MeasureTheory.Group.IntegralConvolution













namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Matrix Filter InnerProductSpace CovarianceLoss.Interior
  CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

section Coordinates

 
noncomputable def coordMap (b : HilbertBasis ι ℝ H) (s : Finset ι) : H →L[ℝ] EuclideanSpace ℝ s :=
  (EuclideanSpace.equiv s ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : s => innerSL ℝ (b i)

variable (b : HilbertBasis ι ℝ H) (s : Finset ι) (x : H)

theorem norm_coordMap_sq : ‖coordMap b s x‖ ^ 2 = ∑ i ∈ s, ⟪b i, x⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_coe_sort s fun i => ⟪b i, x⟫ ^ 2

theorem hasSum_inner_sq : HasSum (fun i => ⟪b i, x⟫ ^ 2) (‖x‖ ^ 2) := by
  have h1 := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h1
  refine h1.congr_fun fun i => ?_
  rw [real_inner_comm x, sq]

theorem norm_coordMap_le_norm : ‖coordMap b s x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_coordMap_sq]
  exact sum_le_hasSum s (fun i _ => sq_nonneg _) (hasSum_inner_sq b x)

theorem norm_coordMap_mono {s t : Finset ι} (h : s ⊆ t) : ‖coordMap b s x‖ ≤ ‖coordMap b t x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_coordMap_sq, norm_coordMap_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => sq_nonneg _

variable [MeasurableSpace H] [BorelSpace H]



theorem measure_norm_le_eq_iInf [Countable ι] (γ : Measure H) [IsFiniteMeasure γ] (r : ℝ) :
    γ {x | ‖x‖ ≤ r} = ⨅ s : Finset ι, γ {x | ‖coordMap b s x‖ ≤ r} := by
  rw [← Directed.measure_iInter]
  · congr 1
    ext x
    rw [Set.mem_iInter]
    refine ⟨fun h s => (norm_coordMap_le_norm b s x).trans h, fun h => ?_⟩
    have hr : 0 ≤ r := (norm_nonneg _).trans (h ∅)
    rw [Set.mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg _) hr]
    refine hasSum_le_of_sum_le (hasSum_inner_sq b x) fun s => ?_
    rw [← norm_coordMap_sq]
    exact (sq_le_sq₀ (norm_nonneg _) hr).2 (h s)
  · exact fun s => (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
  · classical
    intro s t
    exact ⟨s ∪ t, fun x h => (norm_coordMap_mono b x Finset.subset_union_left).trans h,
      fun x h => (norm_coordMap_mono b x Finset.subset_union_right).trans h⟩
  · exact ⟨∅, measure_ne_top _ _⟩

end Coordinates

variable [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {γ γ' ν : Measure H}

section Shift



theorem measure_norm_add_le [IsGaussian γ] (hγ : ∫ x, x ∂γ = 0) (y : H) (r : ℝ) :
    γ {x | ‖x + y‖ ≤ r} ≤ γ {x | ‖x‖ ≤ r} := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable w := countable_orthonormal b.orthonormal
  rw [measure_norm_le_eq_iInf b]
  refine le_iInf fun s => ?_
  have h0 : ∫ u, u ∂(γ.map (coordMap b s)) = 0 := by
    have h1 := (coordMap b s).integral_id_map (μ := γ) IsGaussian.integrable_id
    rw [h1, hγ, map_zero]
  obtain ⟨S, hS, hμ, -⟩ := exists_eq_multivariateGaussian h0
  have hm (y : EuclideanSpace ℝ s) : MeasurableSet {u : EuclideanSpace ℝ s | ‖u + y‖ ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have hm0 : MeasurableSet {u : EuclideanSpace ℝ s | ‖u‖ ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  calc γ {x | ‖x + y‖ ≤ r}
      ≤ γ (coordMap b s ⁻¹' {u | ‖u + coordMap b s y‖ ≤ r}) := by
        refine measure_mono fun x (hx : ‖x + y‖ ≤ r) => ?_
        rw [Set.mem_preimage, Set.mem_ofPred_eq, ← map_add]
        exact (norm_coordMap_le_norm b s _).trans hx
    _ = γ.map (coordMap b s) {u | ‖u + coordMap b s y‖ ≤ r} :=
        (Measure.map_apply (by fun_prop) (hm _)).symm
    _ ≤ γ.map (coordMap b s) {u | ‖u‖ ≤ r} := by
        rw [hμ]
        exact multivariateGaussian_norm_add_le hS _ r
    _ = γ {x | ‖coordMap b s x‖ ≤ r} := Measure.map_apply (by fun_prop) hm0

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
 
theorem conv_norm_le [IsProbabilityMeasure γ] [IsProbabilityMeasure ν] (r : ℝ) :
    (γ ∗ ν) {x | ‖x‖ ≤ r} = ∫⁻ y, γ {x | ‖x + y‖ ≤ r} ∂ν := by
  have hm : MeasurableSet {x : H | ‖x‖ ≤ r} := measurableSet_le (by fun_prop) measurable_const
  rw [Measure.conv, Measure.map_apply (by fun_prop) hm,
    Measure.prod_apply_symm (hm.preimage (by fun_prop))]
  rfl



theorem normCDF_conv_le [IsGaussian γ] [IsProbabilityMeasure ν] (hγ : ∫ x, x ∂γ = 0) (r : ℝ) :
    normCDF (γ ∗ ν) r ≤ normCDF γ r := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [conv_norm_le]
  refine (lintegral_mono fun y => measure_norm_add_le hγ y r).trans (le_of_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]



theorem exists_measure_norm_add_lt [IsGaussian γ] (hγ : ∫ x, x ∂γ = 0) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : H, M < ‖y‖ → γ {x | ‖x + y‖ ≤ r} < γ {x | ‖x‖ ≤ r} := by
  have hpos : 0 < γ {x | ‖x‖ ≤ r} :=
    (measure_ball_zero_pos hγ hr).trans_le (measure_mono fun x hx => (mem_ball_zero_iff.1 hx).le)
  have h1 : Tendsto (fun n : ℕ => γ {x | (n : ℝ) < ‖x‖}) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := γ) (s := fun n : ℕ => {x : H | (n : ℝ) < ‖x‖})
      (fun n => (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet)
      (fun n k hnk x (hx : (k : ℝ) < ‖x‖) => (Nat.cast_le.2 hnk).trans_lt hx)
      ⟨0, measure_ne_top _ _⟩
    have h3 : ⋂ n : ℕ, {x : H | (n : ℝ) < ‖x‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact lt_asymm hn (Set.mem_iInter.1 hx n)
    rwa [h3, measure_empty] at h2
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const hpos).exists
  refine ⟨n + r, by positivity, fun y hy => lt_of_le_of_lt (measure_mono ?_) hn⟩
  intro x (hx : ‖x + y‖ ≤ r)
  have h2 : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by
    have h3 := norm_sub_le (x + y) x
    rwa [add_sub_cancel_left] at h3
  rw [Set.mem_ofPred_eq]
  linarith



theorem normCDF_conv_lt [IsGaussian γ] [IsGaussian ν] (hγ : ∫ x, x ∂γ = 0) (hν : ∫ x, x ∂ν = 0)
    (hν0 : ν ≠ Measure.dirac 0) {r : ℝ} (hr : 0 < r) : normCDF (γ ∗ ν) r < normCDF γ r := by
  obtain ⟨M, hM0, hM⟩ := exists_measure_norm_add_lt hγ hr
  refine (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 ?_
  have h1 : ∫⁻ y, γ {x | ‖x + y‖ ≤ r} ∂ν < ∫⁻ _, γ {x | ‖x‖ ≤ r} ∂ν := by
    refine lintegral_strict_mono_of_ae_le_of_ae_lt_on aemeasurable_const ?_
      (ae_of_all _ fun y => measure_norm_add_le hγ y r)
      (measure_shell_pos hν hν0 hM0 (lt_add_one M)).ne' (ae_of_all _ fun y hy => hM y hy.1)
    rw [← conv_norm_le]
    exact measure_ne_top _ _
  rw [lintegral_const, measure_univ, mul_one, ← conv_norm_le] at h1
  exact h1

end Shift

section Order



theorem eq_of_covariance_diag [IsGaussian γ] [IsGaussian γ'] (hγ : ∫ x, x ∂γ = 0)
    (hγ' : ∫ x, x ∂γ' = 0) (h : ∀ u : H, covarianceBilin γ u u = covarianceBilin γ' u u) :
    γ = γ' := by
  refine IsGaussian.ext (hγ.trans hγ'.symm) ?_
  ext u v
  have h1 (μ : Measure H) : covarianceBilin μ (u + v) (u + v) =
      covarianceBilin μ u u + 2 * covarianceBilin μ u v + covarianceBilin μ v v := by
    simp only [map_add, _root_.add_apply]
    rw [covarianceBilin_comm v u]
    ring
  have h2 := h (u + v)
  rw [h1, h1, h, h v] at h2
  linarith




theorem normCDF_le_of_covariance_le [IsGaussian γ] [IsGaussian γ'] (hγ : ∫ x, x ∂γ = 0)
    (hγ' : ∫ x, x ∂γ' = 0) (h : ∀ u : H, covarianceBilin γ u u ≤ covarianceBilin γ' u u) (r : ℝ) :
    normCDF γ' r ≤ normCDF γ r := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable w := countable_orthonormal b.orthonormal
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [measure_norm_le_eq_iInf b γ]
  refine le_iInf fun s => ?_
  have h0 (μ : Measure H) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0) :
      ∫ u, u ∂(μ.map (coordMap b s)) = 0 := by
    rw [(coordMap b s).integral_id_map (μ := μ) IsGaussian.integrable_id, hμ, map_zero]
  obtain ⟨S, hS, hμ, hSc⟩ := exists_eq_multivariateGaussian (h0 γ hγ)
  obtain ⟨S', hS', hμ', hSc'⟩ := exists_eq_multivariateGaussian (h0 γ' hγ')
  have h1 : (S' - S).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hS'.isHermitian.sub hS.isHermitian) fun x => ?_
    have h2 := hSc (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    have h3 := hSc' (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    rw [covarianceBilin_map IsGaussian.memLp_two_id] at h2 h3
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    refine h2.symm.le.trans ((h _).trans h3.le)
  have hm0 : MeasurableSet {u : EuclideanSpace ℝ s | ‖u‖ ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have h2 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (normCDF_le_of_le hS h1 r)
  rw [← hμ, ← hμ', Measure.map_apply (by fun_prop) hm0, Measure.map_apply (by fun_prop) hm0] at h2
  exact (measure_mono fun x hx => (norm_coordMap_le_norm b s x).trans hx).trans h2

 
theorem covarianceBilin_conv_self [IsGaussian γ] [IsGaussian ν] (u : H) :
    covarianceBilin (γ ∗ ν) u u = covarianceBilin γ u u + covarianceBilin ν u u := by
  have h1 (μ : Measure H) [IsGaussian μ] : covarianceBilin μ u u = Var[id; μ.map (innerSL ℝ u)] := by
    rw [covarianceBilin_self IsGaussian.memLp_two_id, variance_id_map (by fun_prop)]
    rfl
  have h2 (μ : Measure H) [IsGaussian μ] : μ.map (innerSL ℝ u) =
      gaussianReal (μ[innerSL ℝ u]) (covarianceBilin μ u u).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ u),
      covarianceBilin_self IsGaussian.memLp_two_id]
    rfl
  rw [h1 (γ ∗ ν), Measure.map_conv_continuousLinearMap, h2 γ, h2 ν, gaussianReal_conv_gaussianReal,
    variance_id_gaussianReal, NNReal.coe_add, Real.coe_toNNReal _ (covarianceBilin_self_nonneg u),
    Real.coe_toNNReal _ (covarianceBilin_self_nonneg u)]

 
theorem integral_id_conv_eq_zero [IsGaussian γ] [IsGaussian ν] (hγ : ∫ x, x ∂γ = 0)
    (hν : ∫ x, x ∂ν = 0) : ∫ x, x ∂(γ ∗ ν) = 0 := by
  rw [integral_conv (f := fun x : H => x) IsGaussian.integrable_id]
  have h1 (x : H) : ∫ y, x + y ∂ν = x := by
    rw [integral_add (integrable_const x) IsGaussian.integrable_fun_id, hν, integral_const,
      probReal_univ, one_smul, add_zero]
  simp_rw [h1]
  exact hγ



theorem normCDF_lt_of_covariance_le [IsGaussian γ] [IsGaussian γ'] (hγ : ∫ x, x ∂γ = 0)
    (hγ' : ∫ x, x ∂γ' = 0) (h : ∀ u : H, covarianceBilin γ u u ≤ covarianceBilin γ' u u)
    (hne : γ ≠ γ') {r : ℝ} (hr : 0 < r) : normCDF γ' r < normCDF γ r := by
  obtain ⟨l, hl⟩ : ∃ l, covarianceBilin γ l l < covarianceBilin γ' l l := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_of_covariance_diag hγ hγ' fun u => le_antisymm (h u) (hcon u))
  set D : H →L[ℝ] H →L[ℝ] ℝ := covarianceBilin γ' - covarianceBilin γ with hD
  have hDu (u w : H) : D u w = covarianceBilin γ' u w - covarianceBilin γ u w := rfl
  have hD0 : 0 < D l l := by
    rw [hDu]
    linarith
  set v : H := (√(D l l))⁻¹ • (toDual ℝ H).symm (D l) with hv
  have hvu (u : H) : ⟪v, u⟫ = (√(D l l))⁻¹ * D l u := by
    rw [hv, inner_smul_left, toDual_symm_apply]
    rfl
  have hcs (u : H) : ⟪v, u⟫ ^ 2 ≤ D u u := by
    have h1 : (D l u) ^ 2 ≤ D l l * D u u := by
      refine LinearMap.BilinForm.apply_sq_le_of_symm D.toBilinForm (fun u => ?_)
        ⟨fun u w => ?_⟩ l u
      · exact sub_nonneg.2 (h u)
      · change covarianceBilin γ' u w - covarianceBilin γ u w =
          covarianceBilin γ' w u - covarianceBilin γ w u
        rw [covarianceBilin_comm u w, covarianceBilin_comm (μ := γ) u w]
    rw [hvu, mul_pow, inv_pow, Real.sq_sqrt hD0.le, inv_mul_le_iff₀ hD0]
    exact h1
  set ν : Measure H := (gaussianReal 0 1).map (ContinuousLinearMap.toSpanSingleton ℝ v) with hνd
  have hν : ∫ x, x ∂ν = 0 := by
    rw [hνd, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, integral_id_gaussianReal,
      map_zero]
  have hνu (u : H) : covarianceBilin ν u u = ⟪v, u⟫ ^ 2 := by
    rw [hνd, covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_real_self,
      ContinuousLinearMap.adjoint_toSpanSingleton, variance_id_gaussianReal, NNReal.coe_one, mul_one]
    rfl
  have hν0 : ν ≠ Measure.dirac 0 := by
    intro h0
    have h1 := hνu l
    rw [covarianceBilin_self IsGaussian.memLp_two_id, h0, variance_dirac, hvu, mul_pow, inv_pow,
      Real.sq_sqrt hD0.le] at h1
    have h2 : 0 < (D l l)⁻¹ * D l l ^ 2 := by positivity
    exact h2.ne h1
  calc normCDF γ' r ≤ normCDF (γ ∗ ν) r := by
        refine normCDF_le_of_covariance_le (integral_id_conv_eq_zero hγ hν) hγ' (fun u => ?_) r
        rw [covarianceBilin_conv_self, hνu]
        have h1 := hcs u
        rw [hDu] at h1
        linarith
    _ < normCDF γ r := normCDF_conv_lt hγ hν hν0 hr



theorem normCDF_eq_iff_of_covariance_le [IsGaussian γ] [IsGaussian γ'] (hγ : ∫ x, x ∂γ = 0)
    (hγ' : ∫ x, x ∂γ' = 0) (h : ∀ u : H, covarianceBilin γ u u ≤ covarianceBilin γ' u u)
    {r : ℝ} (hr : 0 < r) : normCDF γ' r = normCDF γ r ↔ γ = γ' :=
  ⟨fun h1 => by_contra fun h2 => (normCDF_lt_of_covariance_le hγ hγ' h h2 hr).ne h1,
    fun h1 => by rw [h1]⟩

end Order

end CovarianceLoss.PersistentCoverage
