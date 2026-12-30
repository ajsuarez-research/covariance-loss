import CovarianceLoss.BasisVariance
import CovarianceLoss.CellStreams.OrderedSpectrum
import CovarianceLoss.GaussianInterval.HarmonicContinuation
import CovarianceLoss.Interior.GaussianNorm
import CovarianceLoss.Intervention.ProjectionTail
















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
  CovarianceLoss.Intervention
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Compact

omit [CompleteSpace H] in
 
theorem norm_le_of_traceNormLE {A : H →L[ℝ] H} {C : ℝ} (hC : 0 ≤ C) (h : TraceNormLE A C) :
    ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC fun x => ?_
  rcases eq_or_ne (A x) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  · have h1 := h.coeff x (A x)
    rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 h0)

omit [CompleteSpace H] in
 
theorem isCompactOperator_starProjection (U : Submodule ℝ H) [FiniteDimensional ℝ U] :
    IsCompactOperator (U.starProjection : H →L[ℝ] H) := by
  have h0 : ProperSpace U := FiniteDimensional.proper ℝ U
  have h1 : IsCompactOperator (U.orthogonalProjectionOnto : H →L[ℝ] U) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  exact h1.clm_comp U.subtypeL

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {E : Type*}
  [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H}

 
theorem isCompactOperator_featureCovariance (hi : MemLp Φ 2 q) :
    IsCompactOperator (featureCovariance q Φ) := by
  obtain ⟨U, -, hfin, hU⟩ := exists_projections H
  set t : ℕ → ℝ := fun j => featureVariance q fun z => Φ z - (U j).starProjection (Φ z) with ht
  have hmem (j : ℕ) : MemLp (fun z => Φ z - (U j).starProjection (Φ z)) 2 q :=
    hi.sub ((U j).starProjection.comp_memLp' hi)
  have ht0 (j : ℕ) : 0 ≤ t j := by
    rw [ht]
    beta_reduce
    rw [featureVariance_eq (hmem j)]
    exact integral_nonneg fun _ => sq_nonneg _
  have hlim : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ∫ z, ‖Φ z - (U j).starProjection (Φ z)‖ ^ 2 ∂q) atTop (𝓝 0) := by
      have h2 := tendsto_integral_of_dominated_convergence (μ := q)
        (F := fun j z => ‖Φ z - (U j).starProjection (Φ z)‖ ^ 2) (f := fun _ => 0)
        (fun z => ‖Φ z‖ ^ 2) (fun j => (hmem j).norm.integrable_sq.aestronglyMeasurable)
        hi.norm.integrable_sq (fun j => ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_starProjection_le (U j) (Φ z)) 2)
        (ae_of_all _ fun z => by
          have h3 := (((hU (Φ z)).const_sub (Φ z)).norm).pow 2
          simpa using h3)
      simpa using h2
    refine squeeze_zero ht0 (fun j => ?_) h1
    rw [ht]
    exact sub_le_self _ (sq_nonneg _)
  have hbound (j : ℕ) := traceNormLE_sub_compress (U j) hi
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun j =>
    (U j).starProjection ∘L featureCovariance q Φ ∘L (U j).starProjection) ?_
      (Eventually.of_forall fun j => ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun j => t j + 2 * √(featureVariance q Φ) * √(t j)) atTop (𝓝 0) := by
      have h5 := hlim.add (((Real.continuous_sqrt.tendsto _).comp hlim).const_mul
        (2 * √(featureVariance q Φ)))
      simpa using h5
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h4
    rw [norm_sub_rev]
    refine norm_le_of_traceNormLE ?_ (hbound j)
    have h6 := ht0 j
    positivity
  · exact ((isCompactOperator_starProjection (U j)).comp_clm
      (featureCovariance q Φ ∘L (U j).starProjection))

end Compact

section Spectrum

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {N : Measure H}
  [IsProbabilityMeasure N]



theorem exists_orderedSpectrum (hL : MemLp id 2 N) (h0 : ∫ x, x ∂N = 0) :
    ∃ (v : ℕ → H) (lam : ℕ → ℝ), IsOrderedSpectrum (featureCovariance N id) v lam ∧
      HasSum lam (∫ x, ‖x‖ ^ 2 ∂N) ∧ ∀ᵐ x ∂N, HasSum (fun j => ⟪v j, x⟫ ^ 2) (‖x‖ ^ 2) := by
  set T := featureCovariance N id with hT
  have hTp : T.IsPositive := featureCovariance_positive N id
  have hTs : (T : H →ₗ[ℝ] H).IsSymmetric := hTp.isSymmetric
  obtain ⟨w, e, μ, he⟩ := exists_eigenbasis (isCompactOperator_featureCovariance hL) hTs
  have hw : Countable w := countable_orthonormal e.orthonormal
  have hin (x : H) : MemLp (fun y : H => ⟪x, y⟫) 2 N := hL.const_inner (𝕜 := ℝ) x
  have hi1 : Integrable (fun y : H => y) N := hL.integrable one_le_two
  have hμ (i : w) : μ i = featureVariance N fun x => ⟪e i, x⟫ := by
    have h1 := featureCovariance_diagonal hL (e i)
    rw [← hT, he i, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at h1
    exact h1
  have hμ' (i : w) : μ i = ∫ x, ⟪e i, x⟫ ^ 2 ∂N := by
    rw [hμ i, featureVariance, integral_inner hi1, h0, inner_zero_right]
    simp only [Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, abs_zero, sub_zero]
  have hμ0 (i : w) : 0 ≤ μ i := by
    rw [hμ' i]
    exact integral_nonneg fun _ => sq_nonneg _
  have hsum : HasSum μ (∫ x, ‖x‖ ^ 2 ∂N) := by
    have h1 := featureVariance_trace e hL
    simp only [id_eq] at h1
    simp only [← hμ] at h1
    convert h1 using 1
    rw [featureVariance]
    simp only [id_eq, h0, norm_zero, zero_pow two_ne_zero, sub_zero]
  have hfin (t : ℝ) (ht : 0 < t) : {i | t ≤ μ i}.Finite := by
    have h1 := hsum.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds ht)
    rw [Filter.eventually_cofinite] at h1
    simpa only [not_lt] using h1
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := exists_decreasing_enumeration hμ0 hfin
  have hre {F : w → ℝ} (hF : ∀ i, μ i = 0 → F i = 0) {A : ℝ} (h : HasSum F A) :=
    hasSum_enumeration hs2 hs4 hμ0 hF h
  refine ⟨fun j => (s j).elim 0 e, fun j => (s j).elim 0 μ, ⟨hs3, fun j => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j k hjk => ?_, fun j => ?_, fun x => ?_⟩, ?_, ?_⟩
  · rcases s j with _ | i
    · exact le_rfl
    · exact hμ0 i
  · beta_reduce at hj ⊢
    rcases h1 : s j with _ | i
    · rw [h1] at hj
      exact absurd hj (lt_irrefl _)
    · exact e.orthonormal.1 i
  · beta_reduce at hj ⊢
    rcases h1 : s j with _ | i
    · rfl
    · rw [h1] at hj
      exact absurd hj (hs1 j i h1).ne'
  · rcases h1 : s j with _ | i
    · exact inner_zero_left _
    · rcases h2 : s k with _ | i'
      · exact inner_zero_right _
      · refine e.orthonormal.2 fun h3 => hjk (hs2 j k i h1 ?_)
        rw [h2, h3]
  · rcases s j with _ | i
    · simp
    · exact he i
  · have h1 : HasSum (fun i => μ i * ⟪e i, x⟫ ^ 2) ⟪T x, x⟫ := by
      refine (e.hasSum_inner_mul_inner (T x) x).congr_fun fun i => ?_
      have h2 : ⟪T x, e i⟫ = ⟪x, T (e i)⟫ := hTs x (e i)
      rw [h2, he i, real_inner_smul_right, real_inner_comm]
      ring
    refine (hre (F := fun i => μ i * ⟪e i, x⟫ ^ 2) (fun i hi => by rw [hi, zero_mul]) h1).congr_fun
      fun j => ?_
    rcases s j with _ | i
    · simp
    · rfl
  · exact hre (fun i hi => hi) hsum
  · have h1 : ∀ᵐ x ∂N, ∀ i, μ i = 0 → ⟪e i, x⟫ ^ 2 = 0 := by
      refine ae_all_iff.2 fun i => ?_
      by_cases h2 : μ i = 0
      · have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (hin (e i)).integrable_sq).1 ((hμ' i).symm.trans h2)
        filter_upwards [h3] with x hx _
        exact hx
      · exact ae_of_all _ fun x h3 => absurd h3 h2
    filter_upwards [h1] with x hx
    have h2 : HasSum (fun i => ⟪e i, x⟫ ^ 2) (‖x‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using e.hasSum_norm_inner_sq x
    refine (hre (F := fun i => ⟪e i, x⟫ ^ 2) hx h2).congr_fun fun j => ?_
    rcases s j with _ | i
    · simp
    · rfl

end Spectrum

section Law

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {N : Measure H}
  [IsGaussian N] {v : ℕ → H} {lam : ℕ → ℝ}

 
noncomputable def normalLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

instance : IsProbabilityMeasure normalLaw := by
  unfold normalLaw
  infer_instance



theorem map_inner_eigenvectors (h0 : ∫ x, x ∂N = 0)
    (h : IsOrderedSpectrum (featureCovariance N id) v lam) :
    N.map (fun x j => ⟪v j, x⟫) = normalLaw.map fun z j => √(lam j) * z j := by
  have hL : MemLp id 2 N := IsGaussian.memLp_two_id
  have hi1 : Integrable (fun y : H => y) N := hL.integrable one_le_two
  have hm (j : ℕ) : Measurable fun x : H => ⟪v j, x⟫ := by fun_prop
  have hcov (j k : ℕ) : cov[fun x => ⟪v j, x⟫, fun x => ⟪v k, x⟫; N] =
      ⟪featureCovariance N id (v j), v k⟫ := by
    rw [← covarianceBilin_apply_eq_cov hL, featureCovariance, Measure.map_id,
      continuousLinearMapOfBilin_apply]
  have hmean (j : ℕ) : ∫ x, ⟪v j, x⟫ ∂N = 0 := by rw [integral_inner hi1, h0, inner_zero_right]
  have hvar (j : ℕ) : Var[fun x => ⟪v j, x⟫; N] = lam j := by
    rw [← covariance_self (hm j).aemeasurable, hcov, h.apply_eq, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rcases (h.nonneg j).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul]
    · rw [h.norm_eq_one j h1, one_pow, mul_one]
  have hind : iIndepFun (fun (j : ℕ) (x : H) => ⟪v j, x⟫) N := by
    rw [iIndepFun_iff_finset]
    intro I
    have hG : HasGaussianLaw (fun x : H => fun i : I => ⟪v i, x⟫) N :=
      IsGaussian.hasGaussianLaw_id.map
        (ContinuousLinearMap.pi fun i : I => (innerSL ℝ (v i) : H →L[ℝ] ℝ))
    refine hG.iIndepFun_of_covariance_eq_zero fun i k hik => ?_
    rw [hcov, h.apply_eq, real_inner_smul_left, h.inner_eq_zero i k fun h1 =>
      hik (Subtype.ext h1), mul_zero]
  have hlaw (j : ℕ) : N.map (fun x => ⟪v j, x⟫) = gaussianReal 0 (lam j).toNNReal := by
    have h1 := IsGaussian.map_eq_gaussianReal (μ := N) (innerSL ℝ (v j))
    simp only [innerSL_apply_apply] at h1
    rw [hmean j] at h1
    rw [← hvar j]
    exact h1
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hind, normalLaw,
    Measure.infinitePi_map_pi (f := fun j (t : ℝ) => √(lam j) * t) _ fun j => by fun_prop]
  congr 1
  funext j
  rw [hlaw j, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (by
    rw [Real.coe_toNNReal _ (h.nonneg j)]
    exact (Real.sq_sqrt (h.nonneg j)).symm)

 
noncomputable def chiSum (lam z : ℕ → ℝ) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (lam j * z j ^ 2)

theorem measurable_chiSum (lam : ℕ → ℝ) : Measurable (chiSum lam) :=
  Measurable.tsum fun j => ((((measurable_pi_apply j).pow_const 2).const_mul _)).ennreal_ofReal

 
theorem normCDF_eq_chiSum (h0 : ∫ x, x ∂N = 0)
    (h : IsOrderedSpectrum (featureCovariance N id) v lam)
    (hsq : ∀ᵐ x ∂N, HasSum (fun j => ⟪v j, x⟫ ^ 2) (‖x‖ ^ 2)) {r : ℝ} (hr : 0 ≤ r) :
    normCDF N r = normalLaw.real {z | chiSum lam z ≤ ENNReal.ofReal (r ^ 2)} := by
  set A : Set (ℕ → ℝ) := {w | ∑' j, ENNReal.ofReal (w j ^ 2) ≤ ENNReal.ofReal (r ^ 2)} with hA
  have hAm : MeasurableSet A := measurableSet_le (Measurable.tsum fun j =>
    ((measurable_pi_apply j).pow_const 2).ennreal_ofReal) measurable_const
  have hm : Measurable fun (x : H) (j : ℕ) => ⟪v j, x⟫ := Measurable.of_eval fun j => by fun_prop
  have hm' : Measurable fun (z : ℕ → ℝ) (j : ℕ) => √(lam j) * z j :=
    Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _
  have h1 : {x : H | ‖x‖ ≤ r} =ᵐ[N] (fun x j => ⟪v j, x⟫) ⁻¹' A := by
    filter_upwards [hsq] with x hx
    change ‖x‖ ≤ r ↔ ∑' j, ENNReal.ofReal (⟪v j, x⟫ ^ 2) ≤ ENNReal.ofReal (r ^ 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hx.summable, hx.tsum_eq,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg r), sq_le_sq₀ (norm_nonneg _) hr]
  have h2 : {z | chiSum lam z ≤ ENNReal.ofReal (r ^ 2)} = (fun z j => √(lam j) * z j) ⁻¹' A := by
    ext z
    simp only [chiSum, hA, Set.preimage_ofPred_eq, Set.mem_ofPred_eq, mul_pow,
      Real.sq_sqrt (h.nonneg _)]
  rw [normCDF, measureReal_congr h1, ← map_measureReal_apply hm hAm, map_inner_eigenvectors h0 h,
    map_measureReal_apply hm' hAm, h2]

end Law

end CovarianceLoss.CellStreams
