import CovarianceLoss.ExternalLimit.FortConditions
import CovarianceLoss.ExternalLimit.GeneralState






































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix LocalizedSampling SpectralCollapse
  CovarianceOrder
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] [DecidableEq m]

section Coordinates



theorem le_re_of_mem_spectrum_neg {J : Matrix m m ℝ} {L : ℝ}
    (hJ : IsGreatest (Complex.re '' spectrum ℂ (J.map Complex.ofRealHom)) (-L)) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((-J).map Complex.ofRealHom)) : L ≤ z.re := by
  have e : (-J).map Complex.ofRealHom = -(J.map Complex.ofRealHom) := by
    ext i j
    simp
  rw [e, ← spectrum.neg_eq, Set.mem_neg] at hz
  have h4 := hJ.2 ⟨-z, hz, rfl⟩
  rw [Complex.neg_re] at h4
  linarith





theorem exists_stepContraction_coordinates {J : Matrix m m ℝ} {L c : ℝ} {γ : ℕ → ℝ}
    (hJ : IsGreatest (Complex.re '' spectrum ℂ (J.map Complex.ofRealHom)) (-L))
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hcL : c / 2 < L) :
    ∃ (κ K : ℝ) (N : ℕ) (T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m),
      T * T' = 1 ∧ T' * T = 1 ∧
        StepContraction γ (T * toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * T') c κ K N := by
  obtain ⟨ρ', hρ', hρ'L⟩ := exists_between hcL
  have hAρ : ∀ z ∈ spectrum ℂ ((-J).map Complex.ofRealHom), ρ' < z.re := fun z hz =>
    hρ'L.trans_le (le_re_of_mem_spectrum_neg hJ hz)
  obtain ⟨G, hG, hco⟩ := exists_lyapunov_norm hAρ
  obtain ⟨T, T', hTT', hT'T, -, hin⟩ := exists_sqrt_coordinates hG
  obtain ⟨κ, K, N, hS⟩ := exists_stepContraction hγpos hγ0 hγsum hratio
    (coercive_coordinates hco hTT' hin) hρ'
  exact ⟨κ, K, N, T, T', hTT', hT'T, hS⟩



theorem conj_lyapunov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T T' : H →L[ℝ] H} (hT'T : T' * T = 1) (a v : H →L[ℝ] H) (c : ℝ) :
    T * a * T' * (T * v * star T) + T * v * star T * star (T * a * T') - c • (T * v * star T) =
      T * (a * v + v * star a - c • v) * star T := by
  have hs : star T * star T' = 1 := star_mul_star_eq_one hT'T
  have e1 : T * a * T' * (T * v * star T) = T * (a * v) * star T := by
    calc T * a * T' * (T * v * star T) = T * a * (T' * T) * v * star T := by
          simp only [mul_assoc]
      _ = T * (a * v) * star T := by rw [hT'T, mul_one, mul_assoc T a v]
  have e2 : T * v * star T * star (T * a * T') = T * (v * star a) * star T := by
    calc T * v * star T * star (T * a * T') = T * v * (star T * star T') * star a * star T := by
          rw [star_mul, star_mul]
          simp only [mul_assoc]
      _ = T * (v * star a) * star T := by rw [hs, mul_one, mul_assoc T v (star a)]
  rw [e1, e2, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]



theorem toEuclideanCLM_lyapunov {J U V : Matrix m m ℝ} {c : ℝ}
    (hV : V * Jᵀ + J * V + c • V = -U) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * toEuclideanCLM (n := m) (𝕜 := ℝ) V +
      toEuclideanCLM (n := m) (𝕜 := ℝ) V * star (toEuclideanCLM (n := m) (𝕜 := ℝ) (-J)) -
        c • toEuclideanCLM (n := m) (𝕜 := ℝ) V = toEuclideanCLM (n := m) (𝕜 := ℝ) U := by
  have e : -J * V + V * (-J)ᵀ - c • V = U := by
    rw [transpose_neg, neg_mul, mul_neg]
    have h1 : -(J * V) + -(V * Jᵀ) - c • V = -(V * Jᵀ + J * V + c • V) := by abel
    rw [h1, hV, neg_neg]
  rw [← toEuclideanCLM_transpose, ← map_mul, ← map_mul, ← map_add, ← map_smul, ← map_sub, e]




theorem posSemidef_of_shifted_lyapunov {J U V : Matrix m m ℝ} {c : ℝ}
    (hJ : ∀ z ∈ spectrum ℂ ((-J).map Complex.ofRealHom), c / 2 < z.re)
    (hV : V * Jᵀ + J * V + c • V = -U) (hU : U.PosSemidef) : V.PosSemidef := by
  have hs : ∀ z ∈ spectrum ℂ ((((-J)ᵀ)ᵀ - (c / 2) • (1 : Matrix m m ℝ)).map Complex.ofRealHom),
      0 < z.re := by
    refine shifted_transpose_spectrum_re fun z hz => hJ z ?_
    rwa [Matrix.transpose_map, Matrix.spectrum_transpose] at hz
  rw [transpose_transpose] at hs
  have h1 : (-J - (c / 2) • (1 : Matrix m m ℝ)) * V + V * (-J - (c / 2) • (1 : Matrix m m ℝ))ᵀ =
      -(V * Jᵀ + J * V + c • V) := by
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, transpose_sub, transpose_smul, transpose_one,
      transpose_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  refine stable_pos (-J - (c / 2) • (1 : Matrix m m ℝ)) V U hs ?_ hU
  rw [h1, hV, neg_neg]

 
theorem tendsto_zero_of_summable_sq {γ : ℕ → ℝ} (hsq : Summable fun k => γ (k + 1) ^ 2) :
    Tendsto γ atTop (𝓝 0) := by
  have h1 := hsq.tendsto_atTop_zero
  have h2 : Tendsto (fun k => |γ (k + 1)|) atTop (𝓝 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h3
    exact h3.congr fun k => Real.sqrt_sq_eq_abs _
  exact (tendsto_add_atTop_iff_nat 1).1
    ((tendsto_zero_iff_abs_tendsto_zero (fun k => γ (k + 1))).2 h2)

end Coordinates

section Fort

variable {μ : Measure Ω} {ℱ : Filtration ℕ m₀} [IsProbabilityMeasure μ] {γ : ℕ → ℝ}
  {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m} {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
  {ϑ : EuclideanSpace ℝ m} {J U V : Matrix m m ℝ}
  {D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L c : ℝ}




theorem tendsto_setIntegral_cexp_fort_event_of_ratio
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hcL : c / 2 < L) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * Jᵀ + J * V + c • V = -U) (i : ℕ) (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k},
        Complex.exp (((√(γ n))⁻¹ * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k}) : ℂ) *
          (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  obtain ⟨κ, K, N, T, T', hTT', hT'T, hS⟩ :=
    exists_stepContraction_coordinates hF.hurwitz.2 hγpos hγ0 hγsum hratio hcL
  have hθm := hF.stronglyMeasurable_state
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      A₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * T' := ⟨_, rfl⟩
  obtain ⟨Γ₁, hΓ₁⟩ : ∃ Γ₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      Γ₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) U * star T := ⟨_, rfl⟩
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      V₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) V * star T := ⟨_, rfl⟩
  rw [← hA₁] at hS
  have hVop : A₁ * V₁ + V₁ * star A₁ - c • V₁ = Γ₁ := by
    rw [hA₁, hV₁, hΓ₁, conj_lyapunov hT'T, toEuclideanCLM_lyapunov hV]
  have hrec (n : ℕ) (ω : Ω) : T (θ (n + 1) ω - ϑ) = (1 - γ (n + 1) • A₁) (T (θ n ω - ϑ)) +
      γ (n + 1) • (T (e (n + 1) ω) + (T (r₁ (n + 1) ω) + T (r₂ (n + 1) ω))) := by
    have e3 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (θ n ω - ϑ) =
        -toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ) := by
      rw [map_neg]
      rfl
    have e1 : A₁ (T (θ n ω - ϑ)) = -T (toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)) := by
      rw [hA₁]
      change T (toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (T' (T (θ n ω - ϑ)))) = _
      rw [apply_apply_of_mul_eq_one hT'T, e3, map_neg]
    have e2 : (1 - γ (n + 1) • A₁) (T (θ n ω - ϑ)) =
        T (θ n ω - ϑ) - γ (n + 1) • A₁ (T (θ n ω - ϑ)) := rfl
    have e5 := hF.recursion n ω
    rw [hlin] at e5
    rw [e2, e1, e5]
    simp only [map_add, map_sub, map_smul, smul_neg, sub_neg_eq_add, smul_add, smul_sub]
    module
  have hY (n : ℕ) : AEStronglyMeasurable (fun ω => T (θ n ω - ϑ)) μ :=
    (T.continuous.comp_stronglyMeasurable
      (((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const)).aestronglyMeasurable
  have hξ (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] fun ω => T (e (k + 1) ω) :=
    T.continuous.comp_stronglyMeasurable (hF.adapted_increment k)
  have hξ2 (k : ℕ) : MemLp (fun ω => T (e (k + 1) ω)) 2 μ := T.comp_memLp' (hF.memLp_increment k)
  have hξ0 (k : ℕ) : μ[fun ω => T (e (k + 1) ω) | ℱ k] =ᵐ[μ] 0 := by
    have h0 : (T ∘ μ[e (k + 1) | ℱ k]) =ᵐ[μ] μ[T ∘ e (k + 1) | ℱ k] :=
      T.comp_condExp_comm ((hF.memLp_increment k).integrable one_le_two)
    filter_upwards [h0, hF.increment k] with ω h1 h2
    have h3 : μ[fun ω => T (e (k + 1) ω) | ℱ k] ω = T (μ[e (k + 1) | ℱ k] ω) := h1.symm
    rw [h3, h2, Pi.zero_apply, map_zero]
  have hq (k : ℕ) : AEStronglyMeasurable (fun ω => T (r₂ (k + 1) ω)) μ :=
    T.continuous.comp_aestronglyMeasurable (hF.measurable_remainder₂ k)
  have hQ (k : ℕ) (v : EuclideanSpace ℝ m) : μ[fun ω => ⟪v, T (e (k + 1) ω)⟫ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω => ⟪v, (Γ₁ + T * D₁ k ω * star T + T * D₂ k ω * star T) v⟫ := by
    have h1 : (fun ω => ⟪v, T (e (k + 1) ω)⟫ ^ 2) = fun ω => ⟪star T v, e (k + 1) ω⟫ ^ 2 := by
      funext ω
      rw [inner_star_apply]
    rw [h1]
    filter_upwards [hF.covariance k (star T v)] with ω hω
    have e6 : Γ₁ + T * D₁ k ω * star T + T * D₂ k ω * star T =
        T * (toEuclideanCLM (n := m) (𝕜 := ℝ) U + D₁ k ω + D₂ k ω) * star T := by
      rw [hΓ₁, mul_add, mul_add, add_mul, add_mul]
    rw [e6]
    exact hω.trans (inner_star_apply T v
      ((toEuclideanCLM (n := m) (𝕜 := ℝ) U + D₁ k ω + D₂ k ω) (star T v)))
  have hEim : MeasurableSet[⨆ k, ℱ k] ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k}) :=
    hF.measurableSet_limit.inter (measurableSet_eventually_mem ℱ (hF.measurable_events i))
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k} →
        ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i :=
    (eventuallyEqSet_iff.1 (hF.ae_eq_inter_eventually i)).mono fun ω hω => hω.2
  have hG₁lim : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k} →
        Tendsto (fun k => T * D₁ k ω * star T) atTop (𝓝 0) := by
    filter_upwards [hF.tendsto_D₁] with ω hω hωE
    have h1 := ((tendsto_const_nhds (x := T)).mul (hω hωE.1)).mul
      (tendsto_const_nhds (x := star T))
    rwa [mul_zero, zero_mul] at h1
  have hΓ0 (x : EuclideanSpace ℝ m) : 0 ≤ ⟪x, Γ₁ x⟫ := by
    have h1 : ⟪x, Γ₁ x⟫ = ⟪star T x, toEuclideanCLM (n := m) (𝕜 := ℝ) U (star T x)⟫ := by
      rw [hΓ₁]
      exact (inner_star_apply T x (toEuclideanCLM (n := m) (𝕜 := ℝ) U (star T x))).symm
    rw [h1, inner_toEuclideanCLM]
    have h2 := hF.posDef.posSemidef.dotProduct_mulVec_nonneg (star T x).ofLp
    rwa [star_trivial] at h2
  obtain ⟨τ, hτ, M, hM⟩ := hF.moment i
  have hp : (0 : ℝ) ≤ 2 + τ := by linarith
  have hTtop : ‖T‖ₑ ^ (2 + τ) * (M : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top) ENNReal.coe_ne_top
  have hM' (k : ℕ) : ∫⁻ ω in B i k, ‖T (e (k + 1) ω)‖ₑ ^ (2 + τ) ∂μ ≤
      ((‖T‖ₑ ^ (2 + τ) * (M : ℝ≥0∞)).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hTtop]
    calc ∫⁻ ω in B i k, ‖T (e (k + 1) ω)‖ₑ ^ (2 + τ) ∂μ
        ≤ ∫⁻ ω in B i k, ‖T‖ₑ ^ (2 + τ) * ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ :=
          lintegral_mono fun ω => by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]
            exact ENNReal.rpow_le_rpow (T.le_opENorm _) hp
      _ = ‖T‖ₑ ^ (2 + τ) * ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top)
      _ ≤ ‖T‖ₑ ^ (2 + τ) * (M : ℝ≥0∞) := by
          gcongr
          exact hM k
  have hG₂m (k : ℕ) : AEStronglyMeasurable (fun ω => T * D₂ k ω * star T) μ :=
    (by fun_prop : Continuous fun X : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m =>
      T * X * star T).comp_aestronglyMeasurable (hF.measurable_D₂ k)
  have hD := hF.tendsto_D₂ i
  rw [Measure.restrict_congr_set (hF.ae_eq_inter_eventually i)] at hD
  have hD' : Tendsto (fun n : ℕ => ENNReal.ofReal (γ n) *
      ∫⁻ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k},
        ‖∑ k ∈ Icc 1 n, T * D₂ k ω * star T‖ₑ ∂μ) atTop (𝓝 0) := by
    have hc0 : ‖T‖ₑ * ‖star T‖ₑ ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
    have h1 := ENNReal.Tendsto.const_mul hD (Or.inr hc0)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
      fun n => ?_
    calc ENNReal.ofReal (γ n) *
          ∫⁻ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
            {ω | ∀ᶠ k in atTop, ω ∈ B i k}, ‖∑ k ∈ Icc 1 n, T * D₂ k ω * star T‖ₑ ∂μ
        ≤ ENNReal.ofReal (γ n) *
          ∫⁻ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
            {ω | ∀ᶠ k in atTop, ω ∈ B i k},
              ‖T‖ₑ * ‖star T‖ₑ * ‖∑ k ∈ Icc 1 n, D₂ k ω‖ₑ ∂μ := by
          refine mul_le_mul' le_rfl (lintegral_mono fun ω => ?_)
          rw [← sum_mul, ← mul_sum]
          exact eNorm_mul_mul_le _ _ _
      _ = _ := by
          rw [lintegral_const_mul' _ _ hc0, mul_left_comm]
  obtain ⟨K', hΞi, hΞ0⟩ := exists_integrable_and_tendsto_of_tendsto_lintegral
    (ν := μ.restrict ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k}))
    (X := fun n ω => ∑ k ∈ Icc 1 n, T * D₂ k ω * star T) (g := γ) (K := 1)
    (fun n => (Finset.aestronglyMeasurable_fun_sum _ fun k _ => hG₂m k).restrict)
    (fun n hn => by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      exact hγpos j) hD'
  obtain ⟨bb, z, hbb, hz, hz0, hrz⟩ := hF.remainder₁ i
  obtain ⟨bb', z', hbb', hz', hz0', hrz'⟩ := hF.remainder₂ i
  have hw0 : Tendsto (fun n => ∫ ω, |‖T (z n ω)‖| ∂μ) atTop (𝓝 0) := by
    have h1 := hz0.const_mul ‖T‖
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) h1
    rw [← integral_const_mul]
    refine integral_mono (T.integrable_comp (hz n)).norm.abs ((hz n).norm.const_mul _)
      fun ω => ?_
    rw [abs_norm]
    exact T.le_opNorm _
  have hw0' : Tendsto (fun n => ∫ ω, |‖T (z' n ω)‖| ∂μ) atTop (𝓝 0) := by
    have h1 := hz0'.const_mul ‖T‖
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) h1
    rw [← integral_const_mul]
    refine integral_mono (T.integrable_comp (hz' n)).norm.abs ((hz' n).norm.const_mul _)
      fun ω => ?_
    rw [abs_norm]
    exact T.le_opNorm _
  have hrw : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k} →
        ∃ M, ∀ n : ℕ, N ≤ n →
          (√(γ (n + 1)))⁻¹ * ‖T (r₁ (n + 1) ω)‖ ≤ M * |‖T (z n ω)‖| := by
    filter_upwards [hbb, hrz, hsub] with ω h1 h2 h3 hωE
    obtain ⟨M₀, hM₀⟩ := h1
    refine ⟨M₀, fun n _ => ?_⟩
    have h4 : (√(γ (n + 1)))⁻¹ • r₁ (n + 1) ω = bb n ω • z n ω := h2 (h3 hωE) n
    have h5 := congrArg (fun x => ‖T x‖) h4
    simp only [map_smul, norm_smul, Real.norm_eq_abs] at h5
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at h5
    rw [h5, abs_norm]
    exact mul_le_mul_of_nonneg_right (hM₀ n) (norm_nonneg _)
  have hqw : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k} →
        ∃ M, ∀ n : ℕ, N ≤ n →
          √(γ n) * ‖∑ k ∈ range n, T (r₂ (k + 1) ω)‖ ≤ M * |‖T (z' n ω)‖| := by
    filter_upwards [hbb', hrz', hsub] with ω h1 h2 h3 hωE
    obtain ⟨M₀, hM₀⟩ := h1
    refine ⟨M₀, fun n _ => ?_⟩
    have h4 : √(γ n) • ∑ k ∈ Icc 1 n, r₂ k ω = bb' n ω • z' n ω := h2 (h3 hωE) n
    have e7 : ∑ k ∈ range n, T (r₂ (k + 1) ω) = T (∑ k ∈ Icc 1 n, r₂ k ω) := by
      rw [map_sum]
      exact sum_range_succ_eq_sum_Icc (fun k => T (r₂ k ω)) n
    have h5 := congrArg (fun x => ‖T x‖) h4
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h5
    rw [e7, h5, abs_norm]
    exact mul_le_mul_of_nonneg_right (hM₀ n) (norm_nonneg _)
  have hst := tendsto_setIntegral_cexp_scaled_of_moment_of_partial_sums (μ := μ) (ℱ := ℱ)
    (A := A₁) (V := V₁) (Γ := Γ₁) (Y := fun n ω => T (θ n ω - ϑ))
    (ξ := fun k ω => T (e (k + 1) ω)) (r := fun k ω => T (r₁ (k + 1) ω))
    (q := fun k ω => T (r₂ (k + 1) ω)) (G₁ := fun k ω => T * D₁ k ω * star T)
    (G₂ := fun k ω => T * D₂ k ω * star T) (B := B i)
    (E := {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k})
    (w := fun n ω => ‖T (z n ω)‖) (w' := fun n ω => ‖T (z' n ω)‖) (K' := K') hS hVop
    hrec hY hξ hξ2 hξ0 hq (hF.measurable_events i) hτ hM' hQ hEim
    (.of_forall fun ω hω => hω.2) hG₁lim hΓ0 hG₂m hΞi hΞ0
    (fun n => (T.integrable_comp (hz n)).norm) hw0 hrw
    (fun n => (T.integrable_comp (hz' n)).norm) hw0' hqw (star T' u) 1
  have hw : ⟪star T' u, V₁ (star T' u)⟫ = u.ofLp ⬝ᵥ V *ᵥ u.ofLp := by
    have e1 : V₁ (star T' u) = T (toEuclideanCLM (n := m) (𝕜 := ℝ) V u) := by
      rw [hV₁]
      change T (toEuclideanCLM (n := m) (𝕜 := ℝ) V (star T (star T' u))) = _
      rw [apply_apply_of_mul_eq_one (star_mul_star_eq_one hT'T)]
    rw [e1, inner_star_apply, apply_apply_of_mul_eq_one hT'T, inner_toEuclideanCLM]
  have e0 : (1 : ℝ) ^ 2 / 2 * (u.ofLp ⬝ᵥ V *ᵥ u.ofLp) = u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2 := by ring
  rw [hw, e0] at hst
  refine hst.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e1 : ⟪star T' u, T (θ n ω - ϑ)⟫ = ⟪u, θ n ω - ϑ⟫ := by
    rw [inner_star_apply, apply_apply_of_mul_eq_one hT'T]
  change Complex.exp ((1 * ((√(γ n))⁻¹ * ⟪star T' u, T (θ n ω - ϑ)⟫) : ℝ) * Complex.I) =
    Complex.exp (((√(γ n))⁻¹ * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I)
  rw [one_mul, e1]






theorem tendsto_setIntegral_cexp_of_fortConditions_of_ratio
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hcL : c / 2 < L) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * Jᵀ + J * V + c • V = -U) (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)},
        Complex.exp (((√(γ n))⁻¹ * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) *
        (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  have hle : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  have hE₀m := hle _ hF.measurableSet_limit
  have hθm := hF.stronglyMeasurable_state
  refine tendsto_setIntegral_of_tendsto_measureReal hE₀m
    (fun i => hE₀m.inter (hle _ (measurableSet_eventually_mem ℱ (hF.measurable_events i))))
    (fun i => Set.inter_subset_left) hF.tendsto_measureReal_inter_eventually (fun n => ?_)
    (fun n ω => (Complex.norm_exp_ofReal_mul_I _).le)
    fun i => tendsto_setIntegral_cexp_fort_event_of_ratio hF hγpos hγ0 hγsum hratio hcL hlin hV i u
  exact ((by fun_prop : Continuous fun s : ℝ =>
    Complex.exp ((s : ℝ) * Complex.I)).comp_stronglyMeasurable
      ((stronglyMeasurable_const.inner
        (((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const)).const_mul _)).aestronglyMeasurable






theorem tendstoInDistribution_of_fortConditions_of_ratio
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hcL : c / 2 < L) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * Jᵀ + J * V + c • V = -U) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hVpsd : V.PosSemidef := posSemidef_of_shifted_lyapunov
    (fun z hz => hcL.trans_le (le_re_of_mem_spectrum_neg hF.hurwitz.2 hz)) hV
    hF.posDef.posSemidef
  have hθm := hF.stronglyMeasurable_state
  refine tendstoInDistribution_cond_of_tendsto_setIntegral_cexp (fun n => ?_)
    hF.measure_limit_ne_zero hVpsd fun t => ?_
  · exact ((((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const).const_smul
      (√(γ n))⁻¹).measurable
  · refine (tendsto_setIntegral_cexp_of_fortConditions_of_ratio hF hγpos hγ0 hγsum hratio hcL
      hlin hV t).congr fun n => ?_
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only
    rw [real_inner_smul_right]





theorem tendstoInDistribution_of_fortConditions_of_C4a
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγdiv : ¬Summable fun k => γ (k + 1))
    (hγsq : Summable fun k => γ (k + 1) ^ 2)
    (hγlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / γ (k + 1)) atTop (𝓝 0))
    (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * Jᵀ + J * V = -U) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hγ0 := tendsto_zero_of_summable_sq hγsq
  refine tendstoInDistribution_of_fortConditions_of_ratio (c := 0) hF hγpos hγ0
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (hγpos k).le).1 hγdiv)
    (tendsto_ratio_of_tendsto_log hγpos hγ0 hγlog) ?_ hlin ?_
  · rw [zero_div]
    exact hF.hurwitz.1
  · rw [zero_smul, add_zero]
    exact hV





theorem tendstoInDistribution_of_fortConditions_of_C4b {γs : ℝ}
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγdiv : ¬Summable fun k => γ (k + 1))
    (hγsq : Summable fun k => γ (k + 1) ^ 2)
    (hγlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / (γ (k + 1) / γs)) atTop (𝓝 1))
    (hγs : 1 / (2 * L) < γs) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * (1 + (2 * γs) • Jᵀ) + (1 + (2 * γs) • J) * V = -((2 * γs) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hL := hF.hurwitz.1
  have hL2 : (0 : ℝ) < 2 * L := mul_pos two_pos hL
  have hγs0 : 0 < γs := lt_trans (div_pos one_pos hL2) hγs
  have h2γ : (2 * γs) ≠ 0 := (mul_pos two_pos hγs0).ne'
  have hγ0 := tendsto_zero_of_summable_sq hγsq
  have hlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / γ (k + 1)) atTop (𝓝 γs⁻¹) := by
    have h1 := hγlog.mul_const γs⁻¹
    rw [one_mul] at h1
    refine h1.congr fun k => ?_
    have hg := (hγpos k).ne'
    have hs := hγs0.ne'
    generalize Real.log (γ k / γ (k + 1)) = x
    field_simp
  have hcL : γs⁻¹ / 2 < L := by
    have h1 : 1 < γs * (2 * L) := by rwa [div_lt_iff₀ hL2] at hγs
    rw [div_eq_mul_inv, inv_mul_lt_iff₀ hγs0]
    linarith
  have hV' : V * Jᵀ + J * V + γs⁻¹ • V = -U := by
    have h1 : V * (1 + (2 * γs) • Jᵀ) + (1 + (2 * γs) • J) * V =
        (2 * γs) • (V * Jᵀ + J * V) + (2 : ℝ) • V := by
      simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
    have h2 : (2 * γs) • (V * Jᵀ + J * V + γs⁻¹ • V) =
        (2 * γs) • (V * Jᵀ + J * V) + (2 : ℝ) • V := by
      rw [smul_add (2 * γs) (V * Jᵀ + J * V), smul_smul, mul_assoc, mul_inv_cancel₀ hγs0.ne',
        mul_one]
    have h3 : (2 * γs) • (V * Jᵀ + J * V + γs⁻¹ • V) = (2 * γs) • (-U) := by
      rw [h2, ← h1, hV, smul_neg]
    have h4 := congrArg (fun X : Matrix m m ℝ => (2 * γs)⁻¹ • X) h3
    simp only [inv_smul_smul₀ h2γ] at h4
    exact h4
  exact tendstoInDistribution_of_fortConditions_of_ratio hF hγpos hγ0
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (hγpos k).le).1 hγdiv)
    (tendsto_ratio_of_tendsto_log hγpos hγ0 hlog) hcL hlin hV'









theorem tendstoInDistribution_of_fortHypotheses_of_steps
    {Q : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {γs : ℝ}
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs)
    (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ n, MemLp (e (n + 1)) 2 μ)
    (hmom : ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hD₂ : ∀ k, AEStronglyMeasurable (D₂ k) μ)
    (hD₂i : ∀ i, ∀ᶠ n in atTop, IntegrableOn (fun ω => ∑ k ∈ Icc 1 n, D₂ k ω) (B' i) μ)
    (hr₂ : ∀ n, AEStronglyMeasurable (r₂ (n + 1)) μ)
    (hV : V * (1 + (2 * γs) • Jᵀ) + (1 + (2 * γs) • J) * V = -((2 * γs) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) :=
  tendstoInDistribution_of_fortConditions_of_C4b
    (fortConditions_of_fortHypotheses hF hθ0 he2 hmom hD₂ hD₂i hr₂) hF.steps_pos hF.steps_diverge
    hF.steps_square hF.steps_ratio hF.gain hlin hV

end Fort

end CovarianceLoss.ExternalLimit
