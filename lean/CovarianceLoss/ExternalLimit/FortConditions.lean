import CovarianceLoss.ExternalLimit.FortMoment
import CovarianceLoss.ExternalLimit.HarmonicSecond




































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix LocalizedSampling SpectralCollapse
  CovarianceOrder
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] [DecidableEq m]






















structure FortConditions (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (γ : ℕ → ℝ)
    (θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m) (h : EuclideanSpace ℝ m → EuclideanSpace ℝ m)
    (ϑ : EuclideanSpace ℝ m) (J U : Matrix m m ℝ)
    (D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (B : ℕ → ℕ → Set Ω) (B' : ℕ → Set Ω) (L : ℝ) : Prop where
  recursion : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • h (θ n ω) + γ (n + 1) • e (n + 1) ω +
    γ (n + 1) • (r₁ (n + 1) ω + r₂ (n + 1) ω)
  initial : StronglyMeasurable[ℱ 0] (θ 0)
   
  root : h ϑ = 0
   
  measurable_field : Measurable h
  smooth : ContDiffAt ℝ 2 h ϑ
   
  gradient : HasFDerivAt h (toEuclideanCLM (n := m) (𝕜 := ℝ) J) ϑ
  hurwitz : 0 < L ∧ IsGreatest (Complex.re '' spectrum ℂ (J.map Complex.ofRealHom)) (-L)
   
  adapted_increment : ∀ n, StronglyMeasurable[ℱ (n + 1)] (e (n + 1))
  memLp_increment : ∀ n, MemLp (e (n + 1)) 2 μ
  increment : ∀ n, μ[e (n + 1) | ℱ n] =ᵐ[μ] 0
   
  measurable_events : ∀ i k, MeasurableSet[ℱ k] (B i k)
  moment : ∀ i, ∃ τ : ℝ, 0 < τ ∧
    ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M
  tendsto_events : ∀ i, ∀ᵐ ω ∂μ, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ) →
    ∀ᶠ k in atTop, (ω ∈ B i k ↔ ω ∈ B' i)
  tendsto_prob : Tendsto (fun i =>
    (ProbabilityTheory.cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (B' i)) atTop (𝓝 1)
   
  covariance : ∀ k w, μ[fun ω => ⟪w, e (k + 1) ω⟫ ^ 2 | ℱ k] =ᵐ[μ]
    fun ω => ⟪w, (toEuclideanCLM (n := m) (𝕜 := ℝ) U + D₁ k ω + D₂ k ω) w⟫
  posDef : U.PosDef
  tendsto_D₁ : ∀ᵐ ω ∂μ, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ) →
    Tendsto (fun k => D₁ k ω) atTop (𝓝 0)
  measurable_D₂ : ∀ k, AEStronglyMeasurable (D₂ k) μ
  tendsto_D₂ : ∀ i, Tendsto (fun n => ENNReal.ofReal (γ n) *
    ∫⁻ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i,
      ‖∑ k ∈ Icc 1 n, D₂ k ω‖ₑ ∂μ) atTop (𝓝 0)
   
  adapted_remainder : ∀ n, StronglyMeasurable[ℱ (n + 1)] fun ω => r₁ (n + 1) ω + r₂ (n + 1) ω
  measurable_remainder₂ : ∀ n, AEStronglyMeasurable (r₂ (n + 1)) μ
  remainder₁ : ∀ i, ∃ (b : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ m),
    (∀ᵐ ω ∂μ, ∃ M, ∀ n, |b n ω| ≤ M) ∧ (∀ n, Integrable (z n) μ) ∧
      Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i →
          ∀ n, (√(γ (n + 1)))⁻¹ • r₁ (n + 1) ω = b n ω • z n ω
  remainder₂ : ∀ i, ∃ (b : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ m),
    (∀ᵐ ω ∂μ, ∃ M, ∀ n, |b n ω| ≤ M) ∧ (∀ n, Integrable (z n) μ) ∧
      Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i →
          ∀ n, √(γ n) • ∑ k ∈ Icc 1 n, r₂ k ω = b n ω • z n ω

section General

variable {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {γ : ℕ → ℝ}
  {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m} {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
  {ϑ : EuclideanSpace ℝ m} {J U : Matrix m m ℝ}
  {D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L : ℝ}

 
theorem FortConditions.stronglyMeasurable_state
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) (n : ℕ) :
    StronglyMeasurable[ℱ n] (θ n) := by
  induction n with
  | zero => exact hF.initial
  | succ n ih =>
    have h1 : θ (n + 1) = fun ω => θ n ω + γ (n + 1) • h (θ n ω) + γ (n + 1) • e (n + 1) ω +
        γ (n + 1) • (r₁ (n + 1) ω + r₂ (n + 1) ω) := funext fun ω => hF.recursion n ω
    rw [h1]
    have h2 : StronglyMeasurable[ℱ (n + 1)] fun ω => h (θ n ω) :=
      ((hF.measurable_field.comp ih.measurable).stronglyMeasurable).mono (ℱ.mono n.le_succ)
    exact (((ih.mono (ℱ.mono n.le_succ)).add (h2.const_smul (γ (n + 1)))).add
      ((hF.adapted_increment n).const_smul (γ (n + 1)))).add
        ((hF.adapted_remainder n).const_smul (γ (n + 1)))

 
theorem FortConditions.measurableSet_limit
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) :
    MeasurableSet[⨆ k, ℱ k] {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} :=
  measurableSet_tendsto (𝓝 ϑ) fun q =>
    ((hF.stronglyMeasurable_state q).mono
      (le_iSup (fun k => (ℱ k : MeasurableSpace Ω)) q)).measurable

 
theorem FortConditions.measure_limit_ne_zero
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) :
    μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ≠ 0 := by
  intro h0
  have h1 : cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} = 0 := by
    rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 h0, smul_zero]
  have h2 := hF.tendsto_prob
  rw [h1] at h2
  simp only [FunLike.coe_zero, Pi.zero_apply] at h2
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h2)



theorem FortConditions.ae_eq_inter_eventually
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) (i : ℕ) :
    ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i : Set Ω) =ᵐ[μ]
      ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k} : Set Ω) := by
  rw [eventuallyEqSet_iff]
  filter_upwards [hF.tendsto_events i] with ω hω
  refine ⟨fun h1 => ⟨h1.1, (hω h1.1).mono fun k hk => hk.2 h1.2⟩, fun h1 => ⟨h1.1, ?_⟩⟩
  have h2 : ∀ᶠ k in atTop, ω ∈ B i k := h1.2
  obtain ⟨k, hk1, hk2⟩ := ((hω h1.1).and h2).exists
  exact hk1.1 hk2



theorem FortConditions.tendsto_measureReal_inter_eventually [IsFiniteMeasure μ]
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) :
    Tendsto (fun i => μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k})) atTop
      (𝓝 (μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})) := by
  have h3 (i : ℕ) : μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k}) =
      μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i) :=
    measureReal_congr (hF.ae_eq_inter_eventually i).symm
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Set Ω, E₀ = {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} := ⟨_, rfl⟩
  have hE₀m : MeasurableSet E₀ := by
    rw [hE₀]
    exact (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) _ hF.measurableSet_limit
  have hp0 : μ.real E₀ ≠ 0 := by
    rw [hE₀]
    exact ENNReal.toReal_ne_zero.2 ⟨hF.measure_limit_ne_zero, measure_ne_top _ _⟩
  have h1 := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hF.tendsto_prob).const_mul
    (μ.real E₀)
  rw [ENNReal.toReal_one, mul_one] at h1
  simp only [h3]
  rw [← hE₀]
  refine h1.congr fun i => ?_
  have h2 : μ.real E₀ * (cond μ E₀ (B' i)).toReal = μ.real (E₀ ∩ B' i) := by
    rw [cond_apply hE₀m, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, mul_inv_cancel_left₀ hp0]
  rw [← h2, hE₀]
  rfl






theorem fortConditions_of_fortHypotheses
    {Q : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {γs : ℝ}
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs)
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ n, MemLp (e (n + 1)) 2 μ)
    (hmom : ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hD₂ : ∀ k, AEStronglyMeasurable (D₂ k) μ)
    (hD₂i : ∀ i, ∀ᶠ n in atTop, IntegrableOn (fun ω => ∑ k ∈ Icc 1 n, D₂ k ω) (B' i) μ)
    (hr₂ : ∀ n, AEStronglyMeasurable (r₂ (n + 1)) μ) :
    FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L where
  recursion := hF.recursion
  initial := hθ0
  root := hF.root
  measurable_field := hF.measurable_field
  smooth := hF.smooth
  gradient := hF.gradient
  hurwitz := hF.hurwitz
  adapted_increment := hF.adapted_increment
  memLp_increment := he2
  increment := hF.increment
  measurable_events := hF.measurable_events
  moment := hmom
  tendsto_events := fun i => .of_forall fun ω => hF.tendsto_events i ω
  tendsto_prob := hF.tendsto_prob
  covariance := fun k w => (hF.covariance k w).trans (.of_forall fun ω =>
    congrArg (fun X : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m => ⟪w, X w⟫)
      (hF.covariance_split k ω))
  posDef := hF.posDef
  tendsto_D₁ := hF.tendsto_D₁
  measurable_D₂ := hD₂
  tendsto_D₂ := fun i => by
    have h1 := ENNReal.tendsto_ofReal (hF.tendsto_D₂ i)
    rw [ENNReal.ofReal_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun n => zero_le) ?_
    filter_upwards [hD₂i i, eventually_ge_atTop 1] with n hn hn1
    have hγ : 0 ≤ γ n := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      exact (hF.steps_pos j).le
    have hfin : ∫⁻ ω in B' i, ‖∑ k ∈ Icc 1 n, D₂ k ω‖ₑ ∂μ ≠ ∞ :=
      (hasFiniteIntegral_iff_eNorm.1 hn.2).ne
    rw [ENNReal.ofReal_mul hγ, integral_norm_eq_lintegral_eNorm hn.1, ENNReal.ofReal_toReal hfin]
    exact mul_le_mul' le_rfl (lintegral_mono_set Set.inter_subset_right)
  adapted_remainder := hF.adapted_remainder
  measurable_remainder₂ := hr₂
  remainder₁ := fun i => by
    obtain ⟨b, z, hb, hz, hz0, hrz⟩ := hF.remainder₁ i
    exact ⟨b, z, hb, hz, hz0, .of_forall fun ω hω n => hrz n ω hω.2⟩
  remainder₂ := fun i => by
    obtain ⟨b, z, hb, hz, hz0, hrz⟩ := hF.remainder₂ i
    exact ⟨b, z, hb, hz, hz0, .of_forall fun ω hω n => hrz n ω hω.2⟩

end General

section Helpers

omit [Fintype m] [DecidableEq m] in



theorem exists_integrable_and_tendsto_of_tendsto_lintegral {F : Type*} [NormedAddCommGroup F]
    {ν : Measure Ω} {X : ℕ → Ω → F} {g : ℕ → ℝ} {K : ℕ}
    (hX : ∀ n, AEStronglyMeasurable (X n) ν) (hg : ∀ n ≥ K, 0 < g n)
    (h : Tendsto (fun n => ENNReal.ofReal (g n) * ∫⁻ ω, ‖X n ω‖ₑ ∂ν) atTop (𝓝 0)) :
    ∃ K', (∀ n ≥ K', Integrable (X n) ν) ∧
      Tendsto (fun n => g n * ∫ ω, ‖X n ω‖ ∂ν) atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (h.eventually (eventually_lt_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
  refine ⟨max K K₀, fun n hn => ?_, ?_⟩
  · have hfin : ∫⁻ ω, ‖X n ω‖ₑ ∂ν ≠ ∞ := by
      intro htop
      have h1 := hK₀ n (le_of_max_le_right hn)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hg n (le_of_max_le_left hn))).ne'] at h1
      exact not_top_lt h1
    exact ⟨hX n, hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 hfin)⟩
  · have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg n hn).le,
      integral_norm_eq_lintegral_eNorm (hX n)]

omit [Fintype m] [DecidableEq m] in
theorem eNorm_mul_mul_le {𝔸 : Type*} [NormedRing 𝔸] (x y z : 𝔸) :
    ‖x * y * z‖ₑ ≤ ‖x‖ₑ * ‖z‖ₑ * ‖y‖ₑ := by
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖x * y * z‖ ≤ ‖x * y‖ * ‖z‖ := norm_mul_le _ _
    _ ≤ ‖x‖ * ‖y‖ * ‖z‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

omit [Fintype m] [DecidableEq m] in
theorem sum_range_succ_eq_sum_Icc {G : Type*} [AddCommMonoid G] (f : ℕ → G) (n : ℕ) :
    ∑ k ∈ range n, f (k + 1) = ∑ k ∈ Icc 1 n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]

end Helpers

section Fort

variable {μ : Measure Ω} {ℱ : Filtration ℕ m₀} [IsProbabilityMeasure μ]
  {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m} {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
  {ϑ : EuclideanSpace ℝ m} {J U V : Matrix m m ℝ}
  {D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L a : ℝ}




theorem tendsto_setIntegral_cexp_fort_event_of_conditions
    (hF : FortConditions μ ℱ (fun k : ℕ => (a + (k : ℝ))⁻¹) θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (ha : 0 ≤ a) (hL : 1 / 2 < L)
    (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (i : ℕ) (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k},
        Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k}) : ℂ) *
          (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  obtain ⟨hA2, ρ, N, T, T', hρ, hρ1, hN, hTT', hT'T, hc⟩ :=
    exists_contracting_coordinates hL hF.hurwitz.2 ha
  have hV' : lyapunovShift (-J) * V + V * (lyapunovShift (-J))ᵀ = U :=
    (fort_covariance (-J) U V).1 (by rw [neg_neg]; exact hV)
  have hθm := hF.stronglyMeasurable_state
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      A₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * T' := ⟨_, rfl⟩
  obtain ⟨Γ₁, hΓ₁⟩ : ∃ Γ₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      Γ₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) U * star T := ⟨_, rfl⟩
  rw [← hA₁] at hc
  have hrec (n : ℕ) (ω : Ω) : T (θ (n + 1) ω - ϑ) = (1 - (a + n + 1)⁻¹ • A₁) (T (θ n ω - ϑ)) +
      (a + n + 1)⁻¹ • (T (e (n + 1) ω) + (T (r₁ (n + 1) ω) + T (r₂ (n + 1) ω))) := by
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
          (a + ((n + 1 : ℕ) : ℝ))⁻¹ • (r₁ (n + 1) ω + r₂ (n + 1) ω) := hF.recursion n ω
    rw [hlin, e4] at e5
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
  have hD' : Tendsto (fun n : ℕ => ENNReal.ofReal ((a + (n : ℝ))⁻¹) *
      ∫⁻ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k},
        ‖∑ k ∈ Icc 1 n, T * D₂ k ω * star T‖ₑ ∂μ) atTop (𝓝 0) := by
    have hc0 : ‖T‖ₑ * ‖star T‖ₑ ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
    have h1 := ENNReal.Tendsto.const_mul hD (Or.inr hc0)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
      fun n => ?_
    calc ENNReal.ofReal ((a + (n : ℝ))⁻¹) *
          ∫⁻ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
            {ω | ∀ᶠ k in atTop, ω ∈ B i k}, ‖∑ k ∈ Icc 1 n, T * D₂ k ω * star T‖ₑ ∂μ
        ≤ ENNReal.ofReal ((a + (n : ℝ))⁻¹) *
          ∫⁻ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
            {ω | ∀ᶠ k in atTop, ω ∈ B i k},
              ‖T‖ₑ * ‖star T‖ₑ * ‖∑ k ∈ Icc 1 n, D₂ k ω‖ₑ ∂μ := by
          refine mul_le_mul' le_rfl (lintegral_mono fun ω => ?_)
          rw [← sum_mul, ← mul_sum]
          exact eNorm_mul_mul_le _ _ _
      _ = _ := by
          rw [lintegral_const_mul' _ _ hc0, mul_left_comm]
  obtain ⟨K, hΞi, hΞ0⟩ := exists_integrable_and_tendsto_of_tendsto_lintegral
    (ν := μ.restrict ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k}))
    (X := fun n ω => ∑ k ∈ Icc 1 n, T * D₂ k ω * star T) (g := fun n : ℕ => (a + (n : ℝ))⁻¹)
    (K := 1) (fun n => (Finset.aestronglyMeasurable_fun_sum _ fun k _ => hG₂m k).restrict)
    (fun n hn => inv_pos.2 (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)) hD'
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
        ∃ M, ∀ n : ℕ, √(a + n + 1) * ‖T (r₁ (n + 1) ω)‖ ≤ M * |‖T (z n ω)‖| := by
    filter_upwards [hbb, hrz, hsub] with ω h1 h2 h3 hωE
    obtain ⟨M₀, hM₀⟩ := h1
    refine ⟨M₀, fun n => ?_⟩
    have h4 : (√((a + ((n + 1 : ℕ) : ℝ))⁻¹))⁻¹ • r₁ (n + 1) ω = bb n ω • z n ω :=
      h2 (h3 hωE) n
    have e4 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
      push_cast
      ring
    rw [e4, Real.sqrt_inv, inv_inv] at h4
    have h5 := congrArg (fun x => ‖T x‖) h4
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h5
    rw [h5, abs_norm]
    exact mul_le_mul_of_nonneg_right (hM₀ n) (norm_nonneg _)
  have hqw : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k} →
        ∃ M, ∀ n : ℕ, √((a + (n : ℝ))⁻¹) * ‖∑ k ∈ range n, T (r₂ (k + 1) ω)‖ ≤
          M * |‖T (z' n ω)‖| := by
    filter_upwards [hbb', hrz', hsub] with ω h1 h2 h3 hωE
    obtain ⟨M₀, hM₀⟩ := h1
    refine ⟨M₀, fun n => ?_⟩
    have h4 : √((a + (n : ℝ))⁻¹) • ∑ k ∈ Icc 1 n, r₂ k ω = bb' n ω • z' n ω := h2 (h3 hωE) n
    have e7 : ∑ k ∈ range n, T (r₂ (k + 1) ω) = T (∑ k ∈ Icc 1 n, r₂ k ω) := by
      rw [map_sum]
      exact sum_range_succ_eq_sum_Icc (fun k => T (r₂ k ω)) n
    have h5 := congrArg (fun x => ‖T x‖) h4
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h5
    rw [e7, h5, abs_norm]
    exact mul_le_mul_of_nonneg_right (hM₀ n) (norm_nonneg _)
  have hst := tendsto_setIntegral_cexp_state_of_moment_of_partial_sums (μ := μ) (ℱ := ℱ)
    (A := A₁) (Γ := Γ₁) (Y := fun n ω => T (θ n ω - ϑ)) (ξ := fun k ω => T (e (k + 1) ω))
    (r := fun k ω => T (r₁ (k + 1) ω)) (q := fun k ω => T (r₂ (k + 1) ω))
    (G₁ := fun k ω => T * D₁ k ω * star T) (G₂ := fun k ω => T * D₂ k ω * star T) (B := B i)
    (E := {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k})
    (w := fun n ω => ‖T (z n ω)‖) (w' := fun n ω => ‖T (z' n ω)‖) (K := K) ha hρ hρ1 hN hc
    hrec hY hξ hξ2 hξ0 hq (hF.measurable_events i) hτ hM' hQ hEim
    (.of_forall fun ω hω => hω.2) hG₁lim hΓ0 hG₂m hΞi hΞ0
    (fun n => (T.integrable_comp (hz n)).norm) hw0 hrw
    (fun n => (T.integrable_comp (hz' n)).norm) hw0' hqw (star T' u) 1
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






theorem tendsto_setIntegral_cexp_of_fortConditions
    (hF : FortConditions μ ℱ (fun k : ℕ => (a + (k : ℝ))⁻¹) θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (ha : 0 ≤ a) (hL : 1 / 2 < L)
    (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)},
        Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) *
        (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  have hle : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  have hE₀m := hle _ hF.measurableSet_limit
  have hθm := hF.stronglyMeasurable_state
  refine tendsto_setIntegral_of_tendsto_measureReal hE₀m
    (fun i => hE₀m.inter (hle _ (measurableSet_eventually_mem ℱ (hF.measurable_events i))))
    (fun i => Set.inter_subset_left) hF.tendsto_measureReal_inter_eventually (fun n => ?_)
    (fun n ω => (Complex.norm_exp_ofReal_mul_I _).le)
    fun i => tendsto_setIntegral_cexp_fort_event_of_conditions hF ha hL hlin hV i u
  exact ((by fun_prop : Continuous fun s : ℝ =>
    Complex.exp ((s : ℝ) * Complex.I)).comp_stronglyMeasurable
      ((stronglyMeasurable_const.inner
        (((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const)).const_mul _)).aestronglyMeasurable






theorem tendstoInDistribution_of_fortConditions
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortConditions μ ℱ (fun k : ℕ => (a + (k : ℝ))⁻¹) θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (ha : 0 ≤ a) (hL : 1 / 2 < L)
    (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hA2 := (exists_contracting_coordinates hL hF.hurwitz.2 ha).1
  have hV' : lyapunovShift (-J) * V + V * (lyapunovShift (-J))ᵀ = U :=
    (fort_covariance (-J) U V).1 (by rw [neg_neg]; exact hV)
  have hVpsd : V.PosSemidef :=
    stable_pos _ V U (lyapunovShift_spectrum_re hA2) hV' hF.posDef.posSemidef
  have hθm := hF.stronglyMeasurable_state
  refine tendstoInDistribution_cond_of_tendsto_setIntegral_cexp (fun n => ?_)
    hF.measure_limit_ne_zero hVpsd fun t => ?_
  · exact ((((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const).const_smul
      (√((a + n)⁻¹))⁻¹).measurable
  · refine (tendsto_setIntegral_cexp_of_fortConditions hF ha hL hlin hV t).congr fun n => ?_
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only
    rw [real_inner_smul_right, Real.sqrt_inv, inv_inv]









theorem tendstoInDistribution_of_fortHypotheses_of_partial_sums
    {Q : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortHypotheses μ ℱ (fun k : ℕ => (a + (k : ℝ))⁻¹) θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ n, MemLp (e (n + 1)) 2 μ)
    (hmom : ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hD₂ : ∀ k, AEStronglyMeasurable (D₂ k) μ)
    (hD₂i : ∀ i, ∀ᶠ n in atTop, IntegrableOn (fun ω => ∑ k ∈ Icc 1 n, D₂ k ω) (B' i) μ)
    (hr₂ : ∀ n, AEStronglyMeasurable (r₂ (n + 1)) μ)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hL : 1 / 2 < L := by
    have h1 := hF.gain
    rw [div_lt_one (by linarith [hF.hurwitz.1])] at h1
    linarith
  exact tendstoInDistribution_of_fortConditions
    (fortConditions_of_fortHypotheses hF hθ0 he2 hmom hD₂ hD₂i hr₂) ha hL hlin hV

end Fort

end CovarianceLoss.ExternalLimit
