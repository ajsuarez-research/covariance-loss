import CovarianceLoss.ExternalLimit.FortShift
import CovarianceLoss.ExternalLimit.HarmonicState



































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix LocalizedSampling SpectralCollapse
  CovarianceOrder
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {m : Type*} [Fintype m] [DecidableEq m]



theorem exists_lintegral_moment_of_bounded_on [IsFiniteMeasure μ] {G : Type*}
    [NormedAddCommGroup G] {e : ℕ → Ω → G} {B : ℕ → ℕ → Set Ω}
    (hB : ∀ i k, MeasurableSet (B i k))
    (hbd : ∀ i, ∃ b, ∀ k, ∀ᵐ ω ∂μ, ω ∈ B i k → ‖e (k + 1) ω‖ ≤ b) :
    ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M := by
  intro i
  obtain ⟨b, hb⟩ := hbd i
  have htop : ENNReal.ofReal |b| ^ ((2 : ℝ) + 1) * μ Set.univ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (measure_ne_top _ _)
  refine ⟨1, one_pos, (ENNReal.ofReal |b| ^ ((2 : ℝ) + 1) * μ Set.univ).toNNReal, fun k => ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  calc ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ ((2 : ℝ) + 1) ∂μ
      ≤ ∫⁻ _ in B i k, ENNReal.ofReal |b| ^ ((2 : ℝ) + 1) ∂μ := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' (hB i k)]
        filter_upwards [hb k] with ω hω hmem
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hω hmem).trans (le_abs_self b))
    _ = ENNReal.ofReal |b| ^ ((2 : ℝ) + 1) * μ (B i k) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal |b| ^ ((2 : ℝ) + 1) * μ Set.univ := by
        gcongr
        exact Set.subset_univ _



theorem exists_integral_moment_of_lintegral_moment {G : Type*} [NormedAddCommGroup G]
    {e : ℕ → Ω → G} {B : ℕ → ℕ → Set Ω} (he : ∀ k, AEStronglyMeasurable (e (k + 1)) μ)
    (hmom : ∃ τ : ℝ, 0 < τ ∧
      ∀ i, ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ i, ∃ M : ℝ, ∀ k, ∫ ω in B i k, ‖e (k + 1) ω‖ ^ (2 + τ) ∂μ ≤ M := by
  obtain ⟨τ, hτ, h⟩ := hmom
  refine ⟨τ, hτ, fun i => ?_⟩
  obtain ⟨M, hM⟩ := h i
  exact ⟨M, fun k => (integrableOn_rpow_norm_of_lintegral_le (he k) (by linarith) (hM k)).2⟩

section Events

variable {γ : ℕ → ℝ} {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m}
  {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ϑ : EuclideanSpace ℝ m} {J U : Matrix m m ℝ}
  {Q D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L γs : ℝ}



theorem tendsto_measureReal_inter_eventually_of_fortHypotheses [IsFiniteMeasure μ]
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs)
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) :
    Tendsto (fun i => μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k})) atTop
      (𝓝 (μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})) := by
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Set Ω, E₀ = {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} := ⟨_, rfl⟩
  have hE₀m : MeasurableSet E₀ := by
    rw [hE₀]
    exact (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) _ (measurableSet_tendsto_of_fortHypotheses hF hθ0)
  have hp0 : μ.real E₀ ≠ 0 := by
    rw [hE₀]
    exact ENNReal.toReal_ne_zero.2
      ⟨measure_tendsto_ne_zero_of_fortHypotheses hF, measure_ne_top _ _⟩
  have h1 := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hF.tendsto_prob).const_mul
    (μ.real E₀)
  rw [ENNReal.toReal_one, mul_one] at h1
  rw [← hE₀]
  refine h1.congr fun i => ?_
  have h2 : μ.real E₀ * (cond μ E₀ (B' i)).toReal = μ.real (E₀ ∩ B' i) := by
    rw [cond_apply hE₀m, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, mul_inv_cancel_left₀ hp0]
  have h3 : E₀ ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k} = E₀ ∩ B' i := by
    rw [hE₀]
    exact tendsto_inter_eventually_eq_of_fortHypotheses hF i
  rw [h3, ← h2, hE₀]
  rfl





theorem tendsto_setIntegral_of_fortHypotheses_events [IsFiniteMeasure μ]
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs)
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) {f : ℕ → Ω → ℂ} {g : ℂ}
    (hfm : ∀ n, AEStronglyMeasurable (f n) μ) (hnorm : ∀ n ω, ‖f n ω‖ ≤ 1)
    (hlim : ∀ i, Tendsto (fun n => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k}, f n ω ∂μ) atTop
      (𝓝 ((μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k}) : ℂ) * g))) :
    Tendsto (fun n => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}, f n ω ∂μ) atTop
      (𝓝 ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) * g)) := by
  have hle : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  have hE₀m := hle _ (measurableSet_tendsto_of_fortHypotheses hF hθ0)
  exact tendsto_setIntegral_of_tendsto_measureReal hE₀m
    (fun i => hE₀m.inter (hle _ (measurableSet_eventually_mem ℱ (hF.measurable_events i))))
    (fun i => Set.inter_subset_left)
    (tendsto_measureReal_inter_eventually_of_fortHypotheses hF hθ0) hfm hnorm hlim

end Events




theorem tendstoInDistribution_cond_of_tendsto_setIntegral_cexp [IsFiniteMeasure μ] {E₀ : Set Ω}
    [IsProbabilityMeasure (cond μ E₀)] {X : ℕ → Ω → EuclideanSpace ℝ m} {V : Matrix m m ℝ}
    (hX : ∀ n, Measurable (X n)) (hp0 : μ E₀ ≠ 0) (hV : V.PosSemidef)
    (hlim : ∀ t : EuclideanSpace ℝ m, Tendsto (fun n => ∫ ω in E₀,
        Complex.exp ((⟪t, X n ω⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real E₀ : ℂ) * (Real.exp (-(t.ofLp ⬝ᵥ V *ᵥ t.ofLp / 2)) : ℂ)))) :
    TendstoInDistribution X atTop id (fun _ => cond μ E₀) (multivariateGaussian 0 V) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hX n).aemeasurable) aemeasurable_id
    fun t => ?_
  rw [Measure.map_id]
  have hp0' : (μ.real E₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨hp0, measure_ne_top _ _⟩)
  have h1 := (hlim t).const_mul ((μ.real E₀ : ℂ)⁻¹)
  rw [inv_mul_cancel_left₀ hp0'] at h1
  have h2 : charFun (multivariateGaussian 0 V) t =
      (Real.exp (-(t.ofLp ⬝ᵥ V *ᵥ t.ofLp / 2)) : ℂ) := by
    rw [charFun_multivariateGaussian hV]
    simp
  rw [h2]
  refine h1.congr fun n => ?_
  rw [charFun_apply, integral_map (hX n).aemeasurable (by fun_prop), integral_cond_eq,
    Complex.real_smul, Complex.ofReal_inv]
  have e (ω : Ω) : Complex.exp ((⟪t, X n ω⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪X n ω, t⟫ : ℝ) * Complex.I) := by
    rw [real_inner_comm (X n ω) t]
  simp only [e]

section Fort

variable [IsProbabilityMeasure μ] {θ e r₁ : ℕ → Ω → EuclideanSpace ℝ m}
  {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ϑ : EuclideanSpace ℝ m} {J U V : Matrix m m ℝ}
  {Q D₁ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L a τ : ℝ}




theorem tendsto_setIntegral_cexp_fort_event_of_moment
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ k, MemLp (e (k + 1)) 2 μ) {i : ℕ}
    (hτ : 0 < τ) {M : ℝ≥0} (hM : ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k},
        Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k}) : ℂ) *
          (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  have hL : 1 / 2 < L := by
    have h1 := hF.gain
    rw [div_lt_one (by linarith [hF.hurwitz.1])] at h1
    linarith
  obtain ⟨hA2, ρ, N, T, T', hρ, hρ1, hN, hTT', hT'T, hc⟩ :=
    exists_contracting_coordinates hL hF.hurwitz.2 ha
  have hV' : lyapunovShift (-J) * V + V * (lyapunovShift (-J))ᵀ = U :=
    (fort_covariance (-J) U V).1 (by rw [neg_neg]; exact hV)
  have hθm := stronglyMeasurable_state_of_fortHypotheses hF hθ0
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      A₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * T' := ⟨_, rfl⟩
  obtain ⟨Γ₁, hΓ₁⟩ : ∃ Γ₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      Γ₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) U * star T := ⟨_, rfl⟩
  rw [← hA₁] at hc
  have hrec (n : ℕ) (ω : Ω) : T (θ (n + 1) ω - ϑ) = (1 - (a + n + 1)⁻¹ • A₁) (T (θ n ω - ϑ)) +
      (a + n + 1)⁻¹ • (T (e (n + 1) ω) + T (r₁ (n + 1) ω)) := by
    have e3 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (θ n ω - ϑ) =
        -toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ) := by
      rw [map_neg]
      rfl
    have e1 : A₁ (T (θ n ω - ϑ)) = -T (toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)) := by
      rw [hA₁]
      change T (toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (T' (T (θ n ω - ϑ)))) = _
      rw [apply_apply_of_mul_eq_one hT'T, e3, map_neg]
    have e2 : (1 - (a + n + 1)⁻¹ • A₁) (T (θ n ω - ϑ)) =
        T (θ n ω - ϑ) - (a + n + 1)⁻¹ • A₁ (T (θ n ω - ϑ)) := rfl
    have e4 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
      push_cast
      ring
    have e5 : θ (n + 1) ω = θ n ω + (a + ((n + 1 : ℕ) : ℝ))⁻¹ • h (θ n ω) +
        (a + ((n + 1 : ℕ) : ℝ))⁻¹ • e (n + 1) ω +
          (a + ((n + 1 : ℕ) : ℝ))⁻¹ • (r₁ (n + 1) ω + 0) := hF.recursion n ω
    rw [add_zero, hlin, e4] at e5
    rw [e2, e1, e5]
    simp only [map_add, map_sub, map_smul, smul_neg, sub_neg_eq_add, smul_add, smul_sub]
    module
  have hξ (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] fun ω => T (e (k + 1) ω) :=
    T.continuous.comp_stronglyMeasurable (hF.adapted_increment k)
  have hξ2 (k : ℕ) : MemLp (fun ω => T (e (k + 1) ω)) 2 μ := T.comp_memLp' (he2 k)
  have hξ0 (k : ℕ) : μ[fun ω => T (e (k + 1) ω) | ℱ k] =ᵐ[μ] 0 := by
    have h0 : (T ∘ μ[e (k + 1) | ℱ k]) =ᵐ[μ] μ[T ∘ e (k + 1) | ℱ k] :=
      T.comp_condExp_comm ((he2 k).integrable one_le_two)
    filter_upwards [h0, hF.increment k] with ω h1 h2
    have h3 : μ[fun ω => T (e (k + 1) ω) | ℱ k] ω = T (μ[e (k + 1) | ℱ k] ω) := h1.symm
    rw [h3, h2, Pi.zero_apply, map_zero]
  have hQ (k : ℕ) (v : EuclideanSpace ℝ m) : μ[fun ω => ⟪v, T (e (k + 1) ω)⟫ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω => ⟪v, (T * Q k ω * star T) v⟫ := by
    have h1 : (fun ω => ⟪v, T (e (k + 1) ω)⟫ ^ 2) = fun ω => ⟪star T v, e (k + 1) ω⟫ ^ 2 := by
      funext ω
      rw [inner_star_apply]
    rw [h1]
    filter_upwards [hF.covariance k (star T v)] with ω hω
    exact hω.trans (inner_star_apply T v (Q k ω (star T v)))
  have hQlim : ∀ᵐ ω ∂μ, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ) →
      Tendsto (fun k => T * Q k ω * star T) atTop (𝓝 Γ₁) := by
    filter_upwards [hF.tendsto_D₁] with ω hω hθ
    have h1 : Tendsto (fun k => Q k ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) U)) := by
      have h2 := (hω hθ).const_add (toEuclideanCLM (n := m) (𝕜 := ℝ) U)
      rw [add_zero] at h2
      refine h2.congr fun k => ?_
      have h3 : Q k ω = toEuclideanCLM (n := m) (𝕜 := ℝ) U + D₁ k ω + 0 :=
        hF.covariance_split k ω
      rw [h3, add_zero]
    rw [hΓ₁]
    exact (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
  have hΓ0 (x : EuclideanSpace ℝ m) : 0 ≤ ⟪x, Γ₁ x⟫ := by
    have h1 : ⟪x, Γ₁ x⟫ = ⟪star T x, toEuclideanCLM (n := m) (𝕜 := ℝ) U (star T x)⟫ := by
      rw [hΓ₁]
      exact (inner_star_apply T x (toEuclideanCLM (n := m) (𝕜 := ℝ) U (star T x))).symm
    rw [h1, inner_toEuclideanCLM]
    have h2 := hF.posDef.posSemidef.dotProduct_mulVec_nonneg (star T x).ofLp
    rwa [star_trivial] at h2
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
  obtain ⟨bb, z, hbb, hz, hz0, hrz⟩ := hF.remainder₁ i
  have hz0' : Tendsto (fun n => ∫ ω, ‖T (z n ω)‖ ∂μ) atTop (𝓝 0) := by
    have h1 := hz0.const_mul ‖T‖
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) h1
    rw [← integral_const_mul]
    exact integral_mono (T.integrable_comp (hz n)).norm ((hz n).norm.const_mul _)
      fun ω => T.le_opNorm _
  have hrz' (ω : Ω) (hω : ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k}) (n : ℕ) :
      √(a + n + 1) • T (r₁ (n + 1) ω) = bb n ω • T (z n ω) := by
    rw [tendsto_inter_eventually_eq_of_fortHypotheses hF i] at hω
    have h1 : (√((a + ((n + 1 : ℕ) : ℝ))⁻¹))⁻¹ • r₁ (n + 1) ω = bb n ω • z n ω :=
      hrz n ω hω.2
    have e4 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
      push_cast
      ring
    rw [e4, Real.sqrt_inv, inv_inv] at h1
    have h2 := congrArg T h1
    rwa [T.map_smul, T.map_smul] at h2
  have hst := tendsto_setIntegral_cexp_state_of_moment (μ := μ) (ℱ := ℱ) (A := A₁) (Γ := Γ₁)
    (Y := fun n ω => T (θ n ω - ϑ)) (ξ := fun k ω => T (e (k + 1) ω))
    (r := fun k ω => T (r₁ (k + 1) ω)) (Q := fun k ω => T * Q k ω * star T) (B := B i)
    (E := {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k})
    (bb := bb) (z := fun n ω => T (z n ω)) ha hρ hρ1 hN hc hrec
    (fun n => T.continuous.comp_stronglyMeasurable
      (((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const))
    hξ hξ2 hξ0 (hF.measurable_events i) hτ hM' hQ
    ((measurableSet_tendsto_of_fortHypotheses hF hθ0).inter
      (measurableSet_eventually_mem ℱ (hF.measurable_events i)))
    (.of_forall fun ω hω => hω.2) (hQlim.mono fun ω h1 hω => h1 hω.1) hΓ0
    (hbb.mono fun ω h1 _ => h1) (fun n => T.integrable_comp (hz n)) hz0'
    (.of_forall fun ω hω n => hrz' ω hω n) (star T' u) 1
  have hw : Scheme.limitVariance A₁ Γ₁ (star T' u) = u.ofLp ⬝ᵥ V *ᵥ u.ofLp := by
    rw [hA₁, hΓ₁, limitVariance_conj hTT' hT'T, limitVariance_eq hA2 hV']
  have e0 : (1 : ℝ) ^ 2 / 2 * (u.ofLp ⬝ᵥ V *ᵥ u.ofLp) = u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2 := by ring
  rw [hw, e0] at hst
  refine hst.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e1 : ⟪star T' u, T (θ n ω - ϑ)⟫ = ⟪u, θ n ω - ϑ⟫ := by
    rw [inner_star_apply, apply_apply_of_mul_eq_one hT'T]
  change Complex.exp ((1 * (√(a + n) * ⟪star T' u, T (θ n ω - ϑ)⟫) : ℝ) * Complex.I) =
    Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I)
  rw [one_mul, e1]



theorem tendsto_setIntegral_cexp_of_fortHypotheses_of_moment_of_memLp
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ k, MemLp (e (k + 1)) 2 μ)
    (hmom : ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)},
        Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) *
        (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  have hθm := stronglyMeasurable_state_of_fortHypotheses hF hθ0
  refine tendsto_setIntegral_of_fortHypotheses_events hF hθ0 (fun n => ?_)
    (fun n ω => (Complex.norm_exp_ofReal_mul_I _).le)
    fun i => by
      obtain ⟨τ, hτ, M, hM⟩ := hmom i
      exact tendsto_setIntegral_cexp_fort_event_of_moment hF ha hlin hθ0 he2 hτ hM hV u
  exact ((by fun_prop : Continuous fun s : ℝ =>
    Complex.exp ((s : ℝ) * Complex.I)).comp_stronglyMeasurable
      ((stronglyMeasurable_const.inner
        (((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const)).const_mul _)).aestronglyMeasurable








theorem tendsto_setIntegral_cexp_of_fortHypotheses_of_moment
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0))
    (hmom : ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)},
        Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) *
        (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  obtain ⟨K, hK⟩ := exists_forall_memLp_two_of_fortHypotheses hF
  have hγ : (fun k : ℕ => (a + ((K + k : ℕ) : ℝ))⁻¹) = fun k : ℕ => (a + K + (k : ℝ))⁻¹ := by
    funext k
    push_cast
    rw [add_assoc]
  have hF' : FortHypotheses μ (shiftFiltration ℱ K) (fun k : ℕ => (a + K + (k : ℝ))⁻¹)
      (fun k => θ (K + k)) (fun k => e (K + k)) (fun k => r₁ (K + k)) (fun _ _ => 0) h ϑ J U
      (fun k => Q (K + k)) (fun k => D₁ (K + k)) (fun _ _ => 0) (fun i k => B i (K + k)) B' L
      1 := by
    rw [← hγ]
    exact fortHypotheses_shift hF K
  have hset : {ω | Tendsto (fun q => θ (K + q) ω) atTop (𝓝 ϑ)} =
      {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} :=
    Set.ext fun ω => tendsto_shift_iff (f := fun q => θ q ω) K
  have h1 : Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)},
        Complex.exp ((√(a + K + n) * ⟪u, θ (K + n) ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) *
        (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
    rw [← hset]
    exact tendsto_setIntegral_cexp_of_fortHypotheses_of_moment_of_memLp hF'
      (add_nonneg ha (Nat.cast_nonneg K)) hlin
      (stronglyMeasurable_state_of_fortHypotheses hF hθ0 K)
      (fun k => hK (K + k) (Nat.le_add_right K k))
      (fun i => (hmom i).imp fun τ hτ => ⟨hτ.1, hτ.2.imp fun M hM k => hM (K + k)⟩) hV u
  refine (tendsto_add_atTop_iff_nat K).1 (h1.congr fun n => ?_)
  have e1 : a + K + (n : ℝ) = a + ((n + K : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e1, Nat.add_comm K n]










theorem tendstoInDistribution_of_fortHypotheses_of_moment
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0))
    (hmom : ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hL : 1 / 2 < L := by
    have h1 := hF.gain
    rw [div_lt_one (by linarith [hF.hurwitz.1])] at h1
    linarith
  have hA2 := (exists_contracting_coordinates hL hF.hurwitz.2 ha).1
  have hV' : lyapunovShift (-J) * V + V * (lyapunovShift (-J))ᵀ = U :=
    (fort_covariance (-J) U V).1 (by rw [neg_neg]; exact hV)
  have hVpsd : V.PosSemidef :=
    stable_pos _ V U (lyapunovShift_spectrum_re hA2) hV' hF.posDef.posSemidef
  have hθm := stronglyMeasurable_state_of_fortHypotheses hF hθ0
  refine tendstoInDistribution_cond_of_tendsto_setIntegral_cexp (fun n => ?_)
    (measure_tendsto_ne_zero_of_fortHypotheses hF) hVpsd fun t => ?_
  · exact ((((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const).const_smul
      (√((a + n)⁻¹))⁻¹).measurable
  · refine (tendsto_setIntegral_cexp_of_fortHypotheses_of_moment hF ha hlin hθ0 hmom hV t).congr
      fun n => ?_
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only
    rw [real_inner_smul_right, Real.sqrt_inv, inv_inv]

end Fort

end CovarianceLoss.ExternalLimit
