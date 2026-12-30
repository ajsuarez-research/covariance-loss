import CovarianceLoss.BergerCorollary.Corollary

















namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling SpectralCollapse
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω H ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀}

section Bounded

variable {V : ℕ → Ω → H} {S : H →L[ℝ] H} {τ B : ℝ}

omit [IsProbabilityMeasure μ] in
theorem condMean_zero (m : MeasurableSpace Ω) : condMean μ m (fun _ => 0) = fun _ => 0 := by
  have e : (fun _ : Ω => ENNReal.ofReal 0) = 0 := by
    funext ω
    rw [ENNReal.ofReal_zero, Pi.zero_apply]
  funext ω
  rw [condMean, e, condLExp_zero, Pi.zero_apply, ENNReal.toReal_zero]

theorem condMean_eq_of_le {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : StronglyMeasurable[m₀] f)
    {K : ℝ} (h0 : ∀ ω, 0 ≤ f ω) (hK : ∀ ω, f ω ≤ K) : condMean μ m f =ᵐ[μ] μ[f | m] :=
  condMean_eq_condExp (.of_bound hf.aestronglyMeasurable K
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (h0 ω)).trans_le (hK ω))) h0

theorem condFinite_const (m : MeasurableSpace Ω) (K : ℝ) : CondFinite μ m fun _ => K := by
  refine condLExp_ne_top ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_ne_top

theorem condMean_le_of_le {m : MeasurableSpace Ω} (hm : m ≤ m₀) {f : Ω → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ω, f ω ≤ K) : ∀ᵐ ω ∂μ, condMean μ m f ω ≤ K := by
  filter_upwards [condMean_mono (condFinite_const (μ := μ) m K) hK] with ω hω
  refine hω.trans (le_of_eq ?_)
  rw [condMean, condLExp_const hm, ENNReal.toReal_ofReal hK0]

 
theorem localDifferences_of_bounded (hV : ∀ i, StronglyMeasurable[ℱ (i + 1)] (V (i + 1)))
    (hB : ∀ i ω, ‖V (i + 1) ω‖ ≤ B) (h0 : ∀ i, μ[V (i + 1) | ℱ i] =ᵐ[μ] 0) [CompleteSpace H] :
    LocalDifferences μ ℱ V where
  adapted := hV
  finite i := (condFinite_const (ℱ i) (B ^ 2)).mono fun ω =>
    pow_le_pow_left₀ (norm_nonneg _) (hB i ω) 2
  centred i A hA _ := by
    have hi : Integrable (V (i + 1)) μ :=
      .of_bound ((hV i).mono (ℱ.le _)).aestronglyMeasurable B (ae_of_all _ (hB i))
    rw [← setIntegral_condExp (ℱ.le i) hi hA, integral_congr_ae (ae_restrict_of_ae (h0 i))]
    exact integral_zero _ _

omit [InnerProductSpace ℝ H] in
 
theorem boundedAverages_of_bounded (hB : ∀ i ω, ‖V (i + 1) ω‖ ≤ B) : BoundedAverages μ ℱ V := by
  have h1 : ∀ᵐ ω ∂μ, ∀ i, condSq μ ℱ V i ω ≤ B ^ 2 := ae_all_iff.2 fun i =>
    condMean_le_of_le (ℱ.le i) (sq_nonneg B) fun ω => pow_le_pow_left₀ (norm_nonneg _) (hB i ω) 2
  filter_upwards [h1] with ω hω
  refine ⟨B ^ 2, fun n => (sum_le_sum fun i _ => hω i).trans (le_of_eq ?_)⟩
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]



theorem noiseArray_of_bounded [CompleteSpace H]
    (hV : ∀ i, StronglyMeasurable[ℱ (i + 1)] (V (i + 1))) (hB : ∀ i ω, ‖V (i + 1) ω‖ ≤ B)
    (h0 : ∀ i, μ[V (i + 1) | ℱ i] =ᵐ[μ] 0)
    (hτ : ∀ᵐ ω ∂μ, Tendsto (fun i => (μ[fun ω => ‖V (i + 1) ω‖ ^ 2 | ℱ i]) ω) atTop (𝓝 τ))
    (hS : ∀ x, ∀ᵐ ω ∂μ, Tendsto (fun i => (μ[fun ω => ⟪V (i + 1) ω, x⟫ ^ 2 | ℱ i]) ω) atTop
      (𝓝 ⟪S x, x⟫)) : NoiseArray μ ℱ V S τ where
  toLocalDifferences := localDifferences_of_bounded hV hB h0
  trace := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => Finset.aestronglyMeasurable_fun_sum _
      fun i _ => ((stronglyMeasurable_condMean _).mono (ℱ.le i)).aestronglyMeasurable) ?_
    have h1 : ∀ᵐ ω ∂μ, ∀ i, condSq μ ℱ V i ω = (μ[fun ω => ‖V (i + 1) ω‖ ^ 2 | ℱ i]) ω :=
      ae_all_iff.2 fun i => condMean_eq_of_le (((hV i).mono (ℱ.le _)).norm.pow 2)
        (fun ω => sq_nonneg _) fun ω => pow_le_pow_left₀ (norm_nonneg _) (hB i ω) 2
    filter_upwards [ae_condMean_norm_scaled μ ℱ V, h1, hτ] with ω h2 h3 h4
    refine h4.cesaro.congr fun n => ?_
    simp only [h2, h3, mul_sum]
  lindeberg x ε hε := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => Finset.aestronglyMeasurable_fun_sum _
      fun i _ => ((stronglyMeasurable_condMean _).mono (ℱ.le i)).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * (B * ‖x‖)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const (B * ‖x‖)
      rwa [zero_mul] at h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually_lt_const hε] with n hn
    refine (sum_eq_zero fun i _ => ?_).symm
    have h2 : {ω | ε ≤ |⟪(√(n : ℝ))⁻¹ • V (i + 1) ω, x⟫|} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      have h3 : |⟪(√(n : ℝ))⁻¹ • V (i + 1) ω, x⟫| ≤ (√(n : ℝ))⁻¹ * (B * ‖x‖) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB i ω) (norm_nonneg _))
          (by positivity)
      exact lt_irrefl _ ((show ε ≤ _ from hω).trans_lt (h3.trans_lt hn))
    have h4 : (∅ : Set Ω).indicator (fun ω => ⟪(√(n : ℝ))⁻¹ • V (i + 1) ω, x⟫ ^ 2) =
        fun _ => 0 := Set.indicator_empty _
    rw [h2, h4, condMean_zero]
  projection x t ht := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => Finset.aestronglyMeasurable_fun_sum _
      fun i _ => ((stronglyMeasurable_condMean _).mono (ℱ.le i)).aestronglyMeasurable) ?_
    have h1 : ∀ᵐ ω ∂μ, ∀ i, condInner μ ℱ V x i ω = (μ[fun ω => ⟪V (i + 1) ω, x⟫ ^ 2 | ℱ i]) ω :=
      ae_all_iff.2 fun i => condMean_eq_of_le
        ((((hV i).mono (ℱ.le _)).inner stronglyMeasurable_const).pow 2) (fun ω => sq_nonneg _)
        fun ω => (inner_sq_le _ _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hB i ω) 2) (sq_nonneg _))
    filter_upwards [ae_condMean_inner_scaled μ ℱ V x, h1, hS x] with ω h2 h3 h4
    refine (tendsto_average_floor h4 ht.1).congr fun n => ?_
    simp only [h2, h3, mul_sum]

end Bounded

section Harmonic

variable {a τ ρ : ℝ} {S : Scheme μ ℱ H a} {A Γ : H →L[ℝ] H} [CompleteSpace H]

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem ae_tendsto_condExp_inner_shiftedNoise (C : S.NoiseCovariance Γ) (x : H) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => (μ[fun ω => ⟪S.shiftedNoise (i + 1) ω, x⟫ ^ 2 | ℱ i]) ω) atTop
      (𝓝 ⟪Γ x, x⟫) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ i, (μ[fun ω => ⟪S.shiftedNoise (i + 1) ω, x⟫ ^ 2 | ℱ i]) ω =
      ⟪x, C.shiftedCov (i + 1) ω x⟫ := by
    refine ae_all_iff.2 fun i => ?_
    have h := Scheme.condExp_inner_shiftedNoise C (i + 1) x
    simp only [real_inner_comm x] at h ⊢
    exact h
  filter_upwards [h1, C.tendsto_cov] with ω hω hcov
  have h2 : Tendsto (fun j => ⟪x, C.shiftedCov j ω x⟫) atTop (𝓝 ⟪x, Γ x⟫) :=
    tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ H x).continuous.tendsto Γ).comp
      (C.tendsto_shiftedCov hcov))
  rw [real_inner_comm]
  exact (h2.comp (tendsto_add_atTop_nat 1)).congr fun i => (hω i).symm

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
 
theorem ae_tendsto_condExp_norm_shiftedNoise
    (hτ : ∀ᵐ ω ∂μ, Tendsto (fun k => (μ[fun ω => ‖S.noise k ω‖ ^ 2 | ℱ k]) ω) atTop (𝓝 τ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => (μ[fun ω => ‖S.shiftedNoise (k + 1) ω‖ ^ 2 | ℱ k]) ω) atTop
      (𝓝 τ) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, (μ[fun ω => ‖S.shiftedNoise (k + 1) ω‖ ^ 2 | ℱ k]) ω =
      shiftFactor a (k + 1) ^ 2 * (μ[fun ω => ‖S.noise k ω‖ ^ 2 | ℱ k]) ω := by
    refine ae_all_iff.2 fun k => ?_
    have e : (fun ω => ‖S.shiftedNoise (k + 1) ω‖ ^ 2) =
        shiftFactor a (k + 1) ^ 2 • fun ω => ‖S.noise k ω‖ ^ 2 := by
      funext ω
      rw [Pi.smul_apply, Scheme.shiftedNoise, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        smul_eq_mul, Nat.add_sub_cancel]
    rw [e]
    exact condExp_smul _ _ _
  filter_upwards [h1, hτ] with ω hω h
  have h2 := (((tendsto_shiftFactor a).comp (tendsto_add_atTop_nat 1)).pow 2).mul h
  rw [one_pow, one_mul] at h2
  exact h2.congr fun k => (hω k).symm

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Ω' : Type*}
  [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {W : ℝ → Ω' → H}







theorem tendstoInDistribution_shiftedState (C : S.NoiseCovariance Γ) (ha : 0 ≤ a)
    (hτ : ∀ᵐ ω ∂μ, Tendsto (fun k => (μ[fun ω => ‖S.shiftedNoise (k + 1) ω‖ ^ 2 | ℱ k]) ω) atTop
      (𝓝 τ)) (hρ : 1 / 2 < ρ) (hA : ∀ x, ρ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) (hW : BrownianMoments P Γ W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P) (b : HilbertBasis ι ℝ H)
    (hb : HasSum (fun i => ⟪Γ (b i), b i⟫) τ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • S.shiftedState (n + 1) ω) atTop
      (bergerLimit A W) (fun _ => μ) P := by
  obtain ⟨ρ', h1, h2⟩ := exists_between hρ
  have hB (i : ℕ) (ω : Ω) : ‖S.shiftedNoise (i + 1) ω‖ ≤ S.noiseBound :=
    S.norm_shiftedNoise_le ha _ ω
  have h := tendstoInDistribution_state_zero (S.bergerModel h1 h2 hA hlim)
    (noiseArray_of_bounded (fun i => S.stronglyMeasurable_shiftedNoise i.succ_pos) hB
      (fun i => S.condExp_shiftedNoise (i + 1)) hτ (ae_tendsto_condExp_inner_shiftedNoise C))
    (boundedAverages_of_bounded hB) hW hG b hb
  rw [show ((1 + 1) / 2 : ℝ) = 1 by norm_num, one_smul] at h
  simp only [← Real.sqrt_eq_rpow] at h
  exact h

end Harmonic

end CovarianceLoss.BergerCorollary
