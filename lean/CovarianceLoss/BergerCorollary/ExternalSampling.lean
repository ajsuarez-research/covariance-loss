import CovarianceLoss.BergerCorollary.BoundedNoise
import CovarianceLoss.LocalizedSampling.BrownianSampling





















namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling SpectralCollapse ExternalLimit
open scoped Topology RealInnerProductSpace

section Coordinates

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Γ Λ T T' : H →L[ℝ] H} {W : ℝ → Ω → H}

 
theorem brownianMoments_clm (hW : BrownianMoments P Γ W) (T : H →L[ℝ] H) :
    BrownianMoments P (T * Γ * star T) fun s ω => T (W s ω) where
  measurable := T.continuous.comp_stronglyMeasurable hW.measurable
  memLp s hs x := by
    simp only [← inner_star_apply]
    exact hW.memLp s hs (star T x)
  centred s hs x := by
    simp only [← inner_star_apply]
    exact hW.centred s hs (star T x)
  moment s hs t ht x y := by
    have h := hW.moment s hs t ht (star T x) (star T y)
    simp only [inner_star_apply] at h
    exact h

omit [MeasurableSpace Ω] in
 
theorem bergerFunctional_conj (hTT' : T * T' = 1) (hT'T : T' * T = 1) (Λ : H →L[ℝ] H)
    (W : ℝ → Ω → H) (ω : Ω) :
    bergerFunctional (T * Λ * T') (fun s ω => T (W s ω)) ω = T (bergerFunctional Λ W ω) := by
  have h1 (x : H) : T' (T x) = x := apply_apply_of_mul_eq_one hT'T x
  set e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofContinuousLinearMap T T' hTT' hT'T with he
  have e1 : T * Λ * T' - 1 = T * (Λ - 1) * T' := by
    rw [mul_sub, sub_mul, mul_one, hTT']
  have e2 (s : ℝ) : algPow (T * Λ * T' - 1) s (T (W s ω)) = e (algPow (Λ - 1) s (W s ω)) := by
    rw [e1, algPow_conj hTT' hT'T]
    change T (algPow (Λ - 1) s (T' (T (W s ω)))) = T (algPow (Λ - 1) s (W s ω))
    rw [h1]
  rw [bergerFunctional, bergerFunctional, map_sub]
  simp only [e2]
  rw [e.integral_comp_comm]
  change T (W 1 ω) - T (Λ (T' (T _))) = _
  rw [h1]

end Coordinates

section Matrix

open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] {Ω : Type*} {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {a : ℝ}
  {S : Scheme μ ℱ (EuclideanSpace ℝ m) a} {A Γ : Matrix m m ℝ} {Ω' : Type*} [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {W : ℝ → Ω' → EuclideanSpace ℝ m}

omit [DecidableEq m] in
 
theorem ae_tendsto_condExp_norm_sq {Γ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    (C : S.NoiseCovariance Γ) (ha : 0 ≤ a) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => (μ[fun ω => ‖S.shiftedNoise (k + 1) ω‖ ^ 2 | ℱ k]) ω) atTop
      (𝓝 (LinearMap.trace ℝ (EuclideanSpace ℝ m) Γ)) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, (μ[fun ω => ‖S.shiftedNoise (k + 1) ω‖ ^ 2 | ℱ k]) ω =
      LinearMap.trace ℝ (EuclideanSpace ℝ m) (C.shiftedCov (k + 1) ω) := by
    refine ae_all_iff.2 fun k => ?_
    have h := Scheme.condExp_norm_scaled_sq C ha 1 k
    simp only [Nat.cast_one, Real.sqrt_one, inv_one, one_smul, one_mul] at h
    exact h
  filter_upwards [h1, C.tendsto_cov] with ω hω hcov
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ m)
  have h2 : Tendsto (fun j => LinearMap.trace ℝ (EuclideanSpace ℝ m) (C.shiftedCov j ω)) atTop
      (𝓝 (LinearMap.trace ℝ (EuclideanSpace ℝ m) Γ)) := by
    simp only [LinearMap.trace_eq_sum_inner _ b]
    refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.inner ?_
    exact ((ContinuousLinearMap.apply ℝ _ (b j)).continuous.tendsto Γ).comp
      (C.tendsto_shiftedCov hcov)
  exact (h2.comp (tendsto_add_atTop_nat 1)).congr fun k => (hω k).symm






theorem tendstoInDistribution_bergerLimit_of_corollary
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A)))
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • S.shiftedState (n + 1) ω) atTop
      (bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W) (fun _ => μ) P := by
  obtain ⟨ρ, hρ, hs⟩ := exists_half_lt_re hA
  obtain ⟨G, hG', hco⟩ := exists_lyapunov_norm hs
  obtain ⟨T, T', hTT', hT'T, -, hin⟩ := exists_sqrt_coordinates hG'
  set b := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ m)).toHilbertBasis
  have h := tendstoInDistribution_shiftedState (S := S.conj T T' hT'T) (C.conj T T' hT'T) ha
    (ae_tendsto_condExp_norm_sq (C.conj T T' hT'T) ha) hρ (coercive_coordinates hco hTT' hin)
    (hlim.mono fun ω hω => (tendsto_const_nhds.mul hω).mul tendsto_const_nhds)
    (brownianMoments_clm hW T) (hG.comp_left fun _ => T) b (by
      have h1 := hasSum_fintype fun i => ⟪(T * toEuclideanCLM (n := m) (𝕜 := ℝ) Γ * star T) (b i),
        b i⟫
      convert h1 using 1
      rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ m))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm]
      simp [b])
  have h2 := h.continuous_comp T'.continuous
  have e1 (ω : Ω') : T' (bergerLimit (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T')
      (fun s ω => T (W s ω)) ω) = bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W ω := by
    have e2 : T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T' - 1 =
        T * (toEuclideanCLM (n := m) (𝕜 := ℝ) A - 1) * T' := by
      rw [mul_sub, sub_mul, mul_one, hTT']
    change T' (bergerFunctional (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T' - 1)
      (fun s ω => T (W s ω)) ω) = _
    rw [e2, bergerFunctional_conj hTT' hT'T, apply_apply_of_mul_eq_one hT'T]
    rfl
  have e3 (n : ℕ) (ω : Ω) : T' (√(n : ℝ) • (S.conj T T' hT'T).shiftedState (n + 1) ω) =
      √(n : ℝ) • S.shiftedState (n + 1) ω := by
    rw [map_smul]
    exact congrArg _ (apply_apply_of_mul_eq_one hT'T _)
  refine h2.congr (fun n => ae_of_all _ fun ω => e3 n ω) (ae_of_all _ fun ω => e1 ω)

end Matrix

section Sampling

open Matrix CovarianceLoss.CovarianceOrder CovarianceLoss.GaussianInterval

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ} {U : Matrix E m ℝ}
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)




theorem tendstoInDistribution_bergerLimit_sampling_of_corollary (hcont : ContinuousAt S.kernel p)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → EuclideanSpace ℝ m}
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop (bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U)) W)
      (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) P :=
  tendstoInDistribution_bergerLimit_of_corollary (tangentNoiseCovariance S ha q₀ p hU hP hcont hq)
    ha.le hA (ae_tendsto_tangentScheme_drift S ha q₀ p hU hP hcont hq) hW hG




theorem tendstoInDistribution_sampling_of_corollary (hcont : ContinuousAt S.kernel p)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    {V : Matrix m m ℝ}
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V) := by
  have hΓ := (posDef_tangentContinuationCovariance S p hU hP hA).posSemidef
  obtain ⟨k, v, hW, hG, -⟩ := exists_vectorBrownian hΓ
  have h := tendstoInDistribution_bergerLimit_sampling_of_corollary S ha q₀ p hcont hU hP hA hq
    hW hG
  refine TendstoInDistribution.of_tendsto_charFun h.forall_aemeasurable aemeasurable_id fun t => ?_
  have h1 := h.tendsto_charFun t
  rw [map_bergerLimit hW hG hA hV hΓ] at h1
  rwa [Measure.map_id]

end Sampling

end CovarianceLoss.BergerCorollary
