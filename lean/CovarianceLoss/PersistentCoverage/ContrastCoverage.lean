import CovarianceLoss.ContinuationLimit.ContrastLimit
import CovarianceLoss.PersistentCoverage.ClosedClasses
import CovarianceLoss.PersistentCoverage.ScalarCoverage




















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Portmanteau

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]



theorem tendsto_measure_Icc_of_gaussian {X : ℕ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (h : TendstoInDistribution X atTop id (fun _ => μ) (gaussianReal 0 v.toNNReal)) (s t : ℝ) :
    Tendsto (fun n => μ {ω | X n ω ∈ Set.Icc s t}) atTop
      (𝓝 (gaussianReal 0 v.toNNReal (Set.Icc s t))) := by
  have hna : NullSingletonClass (gaussianReal 0 v.toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.2 hv).ne'
  have h1 : gaussianReal 0 v.toNNReal (frontier (Set.Icc s t)) = 0 := by
    refine ((Set.toFinite {s, t}).subset fun y hy => ?_).measure_zero _
    rcases lt_or_ge t s with hts | hst
    · rw [Set.Icc_eq_empty (not_le.mpr hts), frontier_empty] at hy
      exact absurd hy (Set.notMem_empty y)
    · rwa [frontier_Icc hst] at hy
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Set.Icc s t) (by simpa using h1)
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h2
  refine h2.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Icc]
  rfl

 
theorem tendstoInDistribution_inner {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix m m ℝ}
    (hV : V.PosSemidef) {X : ℕ → Ω → EuclideanSpace ℝ m}
    (h : TendstoInDistribution X atTop id (fun _ => μ) (multivariateGaussian 0 V))
    (u : EuclideanSpace ℝ m) :
    TendstoInDistribution (fun n ω => ⟪u, X n ω⟫) atTop id (fun _ => μ)
      (gaussianReal 0 (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)).toNNReal) := by
  have hc : Continuous fun z : EuclideanSpace ℝ m => ⟪u, z⟫ := by fun_prop
  have h1 := h.continuous_comp hc
  have h2 : (multivariateGaussian 0 V).map ((fun z : EuclideanSpace ℝ m => ⟪u, z⟫) ∘ id) =
      (gaussianReal 0 (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)).toNNReal).map id := by
    rw [Function.comp_id, (measurePreserving_inner_multivariateGaussian hV u).map_eq,
      inner_zero_right, Measure.map_id]
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h3 := h1.tendsto
  simp only [h2] at h3
  exact h3

end Portmanteau

section Contrast

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) {a : ℝ} {p : openSimplex E} {m : Type*} [Fintype m] [DecidableEq m]
  {U : Matrix E m ℝ} {V : Matrix m m ℝ} {f : E → ℝ}

omit [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq m] in
 
theorem inner_tangentCoord_sub (hP : U * Uᵀ = simplexProjector E) (q p : openSimplex E)
    (f : E → ℝ) : ⟪WithLp.toLp 2 (Uᵀ *ᵥ f),
        tangentCoord U ((q : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E))⟫ =
      ∑ x, f x * ((q : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x) := by
  have h1 : U *ᵥ (Uᵀ *ᵥ ((q : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)).ofLp) =
      ((q : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)).ofLp :=
    mulVec_transpose_mulVec hP (sum_sub_openSimplex q p)
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_tangentCoord, star_trivial, dotProduct_comm]
  change (Uᵀ *ᵥ f) ⬝ᵥ _ = _
  rw [dotProduct_transpose_mulVec_mulVec, h1]
  rfl

variable [Nonempty E] [Nonempty m] (ha : 0 < a) (q₀ : openSimplex E)




theorem contrast_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V))
    (hf : ∃ i j, f i ≠ f j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        ((S.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))))) := by
  have hK := S.rowStochastic p
  have hrow := sum_row_of_mem_rowStochastic hK
  have hK0 : ∀ i j, 0 ≤ S.kernel p i j := fun i j => nonneg_of_mem_rowStochastic hK
  obtain ⟨⟨hG, hGS, hSV⟩, -⟩ := scalar_calibration p.2.1 p.2.2 hK0 hrow (S.invariant p) hU hP hA hV hf
  obtain ⟨hVS, -⟩ :=
    sampling_resampling_covariance_order_simplex p.2.1 p.2.2 hK0 hrow (S.invariant p) hU hP hA hV
  have hVpsd : V.PosSemidef := by
    have h1 := hVS.add (tangentCovariance_posDef p.2.1 p.2.2 hU
      (tangent_transpose_mul_ones hU hP)).posSemidef
    rwa [sub_add_cancel] at h1
  set R := S.rule ha q₀ with hR
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, |f y| ≤ B := ⟨∑ y, |f y|, fun y =>
    Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)⟩
  have hfm : Measurable f := measurable_of_countable f
  have hprob (n : ℕ) : IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hfm n
  have hmean (n : ℕ) (x : Fin n → E) : ∫ z, z ∂(R.terminalLaw f n x) =
      ∑ y, f y * (S.state ha q₀ n x : EuclideanSpace ℝ E) y := by
    rw [R.integral_terminalLaw ha hfm hB]
    exact integral_vecLaw _ f
  have hpost : VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E)) fun n x =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x)
        (gaussianReal 0 (contrastVar S p f).toNNReal) := by
    refine vanishesInProbability_of_ae_prefix (fun n => measurable_of_countable _) ?_
    filter_upwards [hq] with ω hω
    exact tendsto_wassersteinTwo_contrast S ha q₀ hcont f hω
  rw [contrastVar_eq_tangent S hP] at hpost
  have hsamp := tendstoInDistribution_inner hVpsd hZ (WithLp.toLp 2 (Uᵀ *ᵥ f))
  have hmain := tendsto_equalTailed_of_gaussian_limits
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
    (ν := fun n ω => R.terminalLaw f n (samplePrefix n ω))
    (c := fun n ω => ∫ z, z ∂(R.terminalLaw f n (samplePrefix n ω)))
    (θ := fun _ _ => ∑ x, f x * (p : EuclideanSpace ℝ E) x) hG
    (hG.trans_le (hGS.trans hSV)) hpost (fun s t => ?_) hα
  · have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hmain
    rwa [ENNReal.toReal_ofReal (limitCoverage_pos hα (div_pos hG
      (hG.trans_le (hGS.trans hSV)))).le] at h1
  · refine (tendsto_measure_Icc_of_gaussian (hG.trans_le (hGS.trans hSV)) hsamp s t).congr
      fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, real_inner_smul_right, inner_tangentCoord_sub hP, hmean, mul_sub,
      Finset.sum_sub_distrib]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in



theorem contrast_limitCoverage (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hf : ∃ i j, f i ≠ f j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))) ≤ 1 - α ∧
      (limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))) = 1 - α ↔ S.kernel p *ᵥ f = f) ∧
      ((S.kernel p).IsIrreducible → limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))) < 1 - α) := by
  have hK := S.rowStochastic p
  obtain ⟨⟨hG, hGS, hSV⟩, hiff, -⟩ := scalar_calibration p.2.1 p.2.2
    (fun i j => nonneg_of_mem_rowStochastic hK) (sum_row_of_mem_rowStochastic hK) (S.invariant p)
    hU hP hA hV hf
  have hV0 := hG.trans_le (hGS.trans hSV)
  have h1 := limitCoverage_le hα (div_pos hG hV0).le ((div_le_one hV0).2 (hGS.trans hSV))
  have h2 := (limitCoverage_eq_iff hα (div_pos hG hV0).le).trans
    ((div_eq_one_iff_eq hV0.ne').trans (eq_comm.trans hiff))
  refine ⟨h1, h2, fun hirr => lt_of_le_of_ne h1 fun h3 => ?_⟩
  obtain ⟨i, j, hij⟩ := hf
  exact hij ((mulVec_eq_self_iff hK hirr f).1 (h2.1 h3) i j)




theorem eigenfunction_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V))
    (hf : ∃ i j, f i ≠ f j) {β : ℝ} (hβ : S.kernel p *ᵥ f = β • f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        ((S.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (2 * β - 1))) := by
  have hK := S.rowStochastic p
  have hrow := sum_row_of_mem_rowStochastic hK
  obtain ⟨⟨hG, hGS, hSV⟩, -⟩ := scalar_calibration p.2.1 p.2.2
    (fun i j => nonneg_of_mem_rowStochastic hK) hrow (S.invariant p) hU hP hA hV hf
  obtain ⟨-, -, -, -, h1⟩ := eigenfunction_variances (p := (p : EuclideanSpace ℝ E).ofLp) p.2.2 hrow
    hU hP hA hV hf hβ
  have h2 := contrast_coverage S ha q₀ hcont hU hP hA hV hq hZ hf hα
  rwa [h1, mul_div_cancel_right₀ _ (hG.trans_le (hGS.trans hSV)).ne'] at h2

end Contrast

end CovarianceLoss.PersistentCoverage
