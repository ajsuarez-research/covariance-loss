import CovarianceLoss.ExternalLimit.FortSteps
import CovarianceLoss.ExternalLimit.LinearizationRate






































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix LocalizedSampling SpectralCollapse
  CovarianceOrder
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] [DecidableEq m]






theorem exists_bounded_smul_of_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {x : ℕ → Ω → F} {W : ℕ → Ω → ℝ} {E : Set Ω}
    (hx : ∀ n, AEStronglyMeasurable (x n) μ) (hW : ∀ n, Integrable (W n) μ)
    (hW0 : Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0))
    (hxW : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, ‖x n ω‖ ≤ M * |W n ω|) :
    ∃ (b : ℕ → Ω → ℝ) (z : ℕ → Ω → F), (∀ᵐ ω ∂μ, ∃ M, ∀ n, |b n ω| ≤ M) ∧
      (∀ n, Integrable (z n) μ) ∧ Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, ω ∈ E → ∀ n, x n ω = b n ω • z n ω := by
  classical
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → Ω → F,
      z = fun n ω => (|W n ω| / max ‖x n ω‖ |W n ω|) • x n ω := ⟨_, rfl⟩
  have hzn (n : ℕ) (ω : Ω) : z n ω = (|W n ω| / max ‖x n ω‖ |W n ω|) • x n ω := by rw [hzdef]
  have hP0 (n : ℕ) (ω : Ω) : 0 ≤ max ‖x n ω‖ |W n ω| := le_max_of_le_right (abs_nonneg _)
  have hzle (n : ℕ) (ω : Ω) : ‖z n ω‖ ≤ |W n ω| := by
    rw [hzn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (hP0 n ω))]
    rcases (hP0 n ω).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, zero_mul]
      exact abs_nonneg _
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  have hzm (n : ℕ) : AEStronglyMeasurable (z n) μ := by
    have h1 : AEMeasurable (fun ω => |W n ω|) μ :=
      (continuous_abs.comp_aestronglyMeasurable (hW n).aestronglyMeasurable).aemeasurable
    have h2 : AEMeasurable (fun ω => max ‖x n ω‖ |W n ω|) μ := (hx n).norm.aemeasurable.max h1
    rw [hzdef]
    exact (h1.div h2).aestronglyMeasurable.smul (hx n)
  have hzi (n : ℕ) : Integrable (z n) μ :=
    Integrable.mono' (hW n).abs (hzm n) (.of_forall fun ω => hzle n ω)
  have hz0 : Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _)
      (fun n => integral_mono (hzi n).norm (hW n).abs (hzle n)) hW0
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → Ω → ℝ, b = fun n ω =>
      if ∃ M, ∀ k, ‖x k ω‖ ≤ M * |W k ω| then max ‖x n ω‖ |W n ω| / |W n ω| else 0 := ⟨_, rfl⟩
  have hbpos (n : ℕ) {ω : Ω} (hc : ∃ M, ∀ k, ‖x k ω‖ ≤ M * |W k ω|) :
      b n ω = max ‖x n ω‖ |W n ω| / |W n ω| := by
    rw [hbdef]
    exact ite_eq_left hc
  have hbneg (n : ℕ) {ω : Ω} (hc : ¬∃ M, ∀ k, ‖x k ω‖ ≤ M * |W k ω|) : b n ω = 0 := by
    rw [hbdef]
    exact ite_eq_right hc
  refine ⟨b, z, .of_forall fun ω => ?_, hzi, hz0, ?_⟩
  · by_cases hc : ∃ M, ∀ k, ‖x k ω‖ ≤ M * |W k ω|
    · obtain ⟨M, hM⟩ := hc
      refine ⟨max M 1, fun n => ?_⟩
      rw [hbpos n ⟨M, hM⟩, abs_of_nonneg (div_nonneg (hP0 n ω) (abs_nonneg _))]
      rcases (abs_nonneg (W n ω)).eq_or_lt with h0 | h0
      · rw [← h0, div_zero]
        exact le_max_of_le_right zero_le_one
      · rw [div_le_iff₀ h0]
        exact max_le ((hM n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le))
          (le_mul_of_one_le_left h0.le (le_max_right _ _))
    · exact ⟨0, fun n => by rw [hbneg n hc, abs_zero]⟩
  · filter_upwards [hxW] with ω hω hωE n
    obtain ⟨M, hM⟩ := hω hωE
    rw [hbpos n ⟨M, hM⟩, hzn, smul_smul]
    rcases (abs_nonneg (W n ω)).eq_or_lt with h0 | h0
    · have h1 : x n ω = 0 := by
        have h2 := hM n
        rw [← h0, mul_zero] at h2
        exact norm_le_zero_iff.1 h2
      rw [h1, smul_zero]
    · have hne0 : |W n ω| ≠ 0 := h0.ne'
      have hne1 : max ‖x n ω‖ |W n ω| ≠ 0 := (lt_max_of_lt_right h0).ne'
      rw [div_mul_div_comm, mul_comm |W n ω|, div_self (mul_ne_zero hne1 hne0), one_smul]






structure WeakFortConditions (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (γ : ℕ → ℝ)
    (θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m) (h : EuclideanSpace ℝ m → EuclideanSpace ℝ m)
    (ϑ : EuclideanSpace ℝ m) (J U : Matrix m m ℝ)
    (D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (B : ℕ → ℕ → Set Ω) (B' : ℕ → Set Ω) (L : ℝ) : Prop where
  recursion : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • h (θ n ω) + γ (n + 1) • e (n + 1) ω +
    γ (n + 1) • (r₁ (n + 1) ω + r₂ (n + 1) ω)
  initial : StronglyMeasurable[ℱ 0] (θ 0)
   
  root : h ϑ = 0
   
  measurable_field : Measurable h
   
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



theorem FortConditions.weak (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) :
    WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L where
  recursion := hF.recursion
  initial := hF.initial
  root := hF.root
  measurable_field := hF.measurable_field
  gradient := hF.gradient
  hurwitz := hF.hurwitz
  adapted_increment := hF.adapted_increment
  memLp_increment := hF.memLp_increment
  increment := hF.increment
  measurable_events := hF.measurable_events
  moment := hF.moment
  tendsto_events := hF.tendsto_events
  tendsto_prob := hF.tendsto_prob
  covariance := hF.covariance
  posDef := hF.posDef
  tendsto_D₁ := hF.tendsto_D₁
  measurable_D₂ := hF.measurable_D₂
  tendsto_D₂ := hF.tendsto_D₂
  adapted_remainder := hF.adapted_remainder
  measurable_remainder₂ := hF.measurable_remainder₂
  remainder₁ := hF.remainder₁
  remainder₂ := hF.remainder₂

 
theorem WeakFortConditions.stronglyMeasurable_state
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) (n : ℕ) :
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

 
theorem WeakFortConditions.measurableSet_limit
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) :
    MeasurableSet[⨆ k, ℱ k] {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} :=
  measurableSet_tendsto (𝓝 ϑ) fun q =>
    ((hF.stronglyMeasurable_state q).mono
      (le_iSup (fun k => (ℱ k : MeasurableSpace Ω)) q)).measurable



theorem WeakFortConditions.ae_eq_inter_eventually
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L) (i : ℕ) :
    ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i : Set Ω) =ᵐ[μ]
      ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k} : Set Ω) := by
  rw [eventuallyEqSet_iff]
  filter_upwards [hF.tendsto_events i] with ω hω
  refine ⟨fun h1 => ⟨h1.1, (hω h1.1).mono fun k hk => hk.2 h1.2⟩, fun h1 => ⟨h1.1, ?_⟩⟩
  have h2 : ∀ᶠ k in atTop, ω ∈ B i k := h1.2
  obtain ⟨k, hk1, hk2⟩ := ((hω h1.1).and h2).exists
  exact hk1.1 hk2

end General

section Fort

variable {μ : Measure Ω} {ℱ : Filtration ℕ m₀} [IsProbabilityMeasure μ] {γ : ℕ → ℝ}
  {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m} {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
  {ϑ : EuclideanSpace ℝ m} {J U V : Matrix m m ℝ}
  {D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L c : ℝ}







theorem WeakFortConditions.exists_dominating_linearization
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hcL : c / 2 < L) (i : ℕ) :
    ∃ W : ℕ → Ω → ℝ, (∀ n, Integrable (W n) μ) ∧
      Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i → ∃ M, ∀ n,
          (√(γ (n + 1)))⁻¹ *
            ‖h (θ n ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)‖ ≤ M * |W n ω| := by
  obtain ⟨κ, K, N, T, T', hTT', hT'T, hS⟩ :=
    exists_stepContraction_coordinates hF.hurwitz.2 hγpos hγ0 hγsum hratio hcL
  have hθm := hF.stronglyMeasurable_state
  have hle : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  obtain ⟨J', hJ'⟩ : ∃ J' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      J' = toEuclideanCLM (n := m) (𝕜 := ℝ) J := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      A₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * T' := ⟨_, rfl⟩
  rw [← hA₁] at hS
  rw [← hJ']
  have hrec (n : ℕ) (ω : Ω) : T (θ (n + 1) ω - ϑ) = (1 - γ (n + 1) • A₁) (T (θ n ω - ϑ)) +
      γ (n + 1) • (T (e (n + 1) ω) +
        ((T (r₁ (n + 1) ω) + T (h (θ n ω) - J' (θ n ω - ϑ))) + T (r₂ (n + 1) ω))) := by
    have e3 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (θ n ω - ϑ) = -J' (θ n ω - ϑ) := by
      rw [hJ', map_neg]
      rfl
    have e1 : A₁ (T (θ n ω - ϑ)) = -T (J' (θ n ω - ϑ)) := by
      rw [hA₁]
      change T (toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (T' (T (θ n ω - ϑ)))) = _
      rw [apply_apply_of_mul_eq_one hT'T, e3, map_neg]
    have e2 : (1 - γ (n + 1) • A₁) (T (θ n ω - ϑ)) =
        T (θ n ω - ϑ) - γ (n + 1) • A₁ (T (θ n ω - ϑ)) := rfl
    rw [e2, e1, hF.recursion n ω]
    simp only [map_add, map_sub, map_smul, smul_neg, sub_neg_eq_add, smul_add, smul_sub]
    module
  have hξ (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] fun ω => T (e (k + 1) ω) :=
    T.continuous.comp_stronglyMeasurable (hF.adapted_increment k)
  have hξ2 (k : ℕ) : MemLp (fun ω => T (e (k + 1) ω)) 2 μ := T.comp_memLp' (hF.memLp_increment k)
  have hξ0 (k : ℕ) : μ[fun ω => T (e (k + 1) ω) | ℱ k] =ᵐ[μ] 0 := by
    have h0 : (T ∘ μ[e (k + 1) | ℱ k]) =ᵐ[μ] μ[T ∘ e (k + 1) | ℱ k] :=
      T.comp_condExp_comm ((hF.memLp_increment k).integrable one_le_two)
    filter_upwards [h0, hF.increment k] with ω h1 h2
    have h3 : μ[fun ω => T (e (k + 1) ω) | ℱ k] ω = T (μ[e (k + 1) | ℱ k] ω) := h1.symm
    rw [h3, h2, Pi.zero_apply, map_zero]
  have hEim : MeasurableSet[⨆ k, ℱ k] ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k}) :=
    hF.measurableSet_limit.inter (measurableSet_eventually_mem ℱ (hF.measurable_events i))
  have hae := eventuallyEqSet_iff.1 (hF.ae_eq_inter_eventually (μ := μ) i)
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k} →
        ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i := hae.mono fun ω hω => hω.2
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
  have hM2 := fun k => setIntegral_norm_sq_le_of_lintegral_le (hξ2 k) hτ (hM' k)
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
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → Ω → ℝ, ε = fun n ω =>
      ‖T‖ * ‖T'‖ * (‖θ n ω - ϑ‖⁻¹ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖) := ⟨_, rfl⟩
  have hεn (n : ℕ) (ω : Ω) :
      ε n ω = ‖T‖ * ‖T'‖ * (‖θ n ω - ϑ‖⁻¹ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖) := by rw [hεdef]
  have hεnn (n : ℕ) (ω : Ω) : 0 ≤ ε n ω := by
    rw [hεn]
    positivity
  have hεm (n : ℕ) : AEStronglyMeasurable (ε n) μ := by
    have hθn : StronglyMeasurable (θ n) := (hθm n).mono (ℱ.le n)
    have hd : StronglyMeasurable fun ω => θ n ω - ϑ := hθn.sub stronglyMeasurable_const
    have hh : StronglyMeasurable fun ω => h (θ n ω) :=
      (hF.measurable_field.comp hθn.measurable).stronglyMeasurable
    have h1 : Measurable fun ω => ‖θ n ω - ϑ‖⁻¹ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖ :=
      hd.norm.measurable.inv.mul
        (hh.sub (J'.continuous.comp_stronglyMeasurable hd)).norm.measurable
    rw [hεdef]
    exact (h1.const_mul _).aestronglyMeasurable
  have hεlim : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k} → Tendsto (fun n => ε n ω) atTop (𝓝 0) := by
    refine .of_forall fun ω hω => ?_
    have h1 := hasFDerivAt_iff_tendsto.1 hF.gradient
    rw [← hJ'] at h1
    simp only [hF.root, sub_zero] at h1
    have h2 := (h1.comp hω.1).const_mul (‖T‖ * ‖T'‖)
    rw [mul_zero] at h2
    exact h2.congr fun n => (hεn n ω).symm
  have hGle (n : ℕ) (ω : Ω) :
      ‖T (h (θ n ω) - J' (θ n ω - ϑ))‖ ≤ |ε n ω| * ‖T (θ n ω - ϑ)‖ := by
    rw [abs_of_nonneg (hεnn n ω), hεn]
    have h1 : ‖θ n ω - ϑ‖ ≤ ‖T'‖ * ‖T (θ n ω - ϑ)‖ := by
      have h2 := T'.le_opNorm (T (θ n ω - ϑ))
      rwa [apply_apply_of_mul_eq_one hT'T] at h2
    have h3 := T.le_opNorm (h (θ n ω) - J' (θ n ω - ϑ))
    rcases (norm_nonneg (θ n ω - ϑ)).eq_or_lt with h0 | h0
    · have h4 : θ n ω - ϑ = 0 := norm_eq_zero.1 h0.symm
      have h5 : h (θ n ω) - J' (θ n ω - ϑ) = 0 := by
        rw [h4, map_zero, sub_zero, sub_eq_zero.1 h4, hF.root]
      rw [h5, map_zero, norm_zero]
      positivity
    · have hne := h0.ne'
      calc ‖T (h (θ n ω) - J' (θ n ω - ϑ))‖ ≤ ‖T‖ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖ := h3
        _ = ‖T‖ * (‖θ n ω - ϑ‖⁻¹ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖) * ‖θ n ω - ϑ‖ := by
            field_simp
        _ ≤ ‖T‖ * (‖θ n ω - ϑ‖⁻¹ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖) *
              (‖T'‖ * ‖T (θ n ω - ϑ)‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ‖T‖ * ‖T'‖ * (‖θ n ω - ϑ‖⁻¹ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖) *
              ‖T (θ n ω - ϑ)‖ := by ring
  obtain ⟨W, hWi, hW0, hWle⟩ := exists_dominating_of_littleO_of_partial_sums (μ := μ) (ℱ := ℱ)
    (Y := fun n ω => T (θ n ω - ϑ)) (ξ := fun k ω => T (e (k + 1) ω))
    (r := fun k ω => T (r₁ (k + 1) ω)) (q := fun k ω => T (r₂ (k + 1) ω))
    (G := fun n ω => T (h (θ n ω) - J' (θ n ω - ϑ))) (ε := ε) (B := B i)
    (E := {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k})
    (w := fun n ω => ‖T (z n ω)‖) (w' := fun n ω => ‖T (z' n ω)‖) hS hrec hξ hξ2 hξ0
    (hF.measurable_events i) hM2 (hle _ hEim) (.of_forall fun ω hω => hω.2)
    (fun n => (T.integrable_comp (hz n)).norm) hw0 hrw
    (fun n => (T.integrable_comp (hz' n)).norm) hw0' hqw hεm hεlim
    (.of_forall fun ω _ => .of_forall fun n => hGle n ω)
  refine ⟨W, hWi, hW0, ?_⟩
  filter_upwards [hWle, hae] with ω h1 h2 hωE
  obtain ⟨M₀, hM₀⟩ := h1 (h2.1 hωE)
  refine ⟨‖T'‖ * M₀, fun n => ?_⟩
  have h3 : ‖h (θ n ω) - J' (θ n ω - ϑ)‖ ≤ ‖T'‖ * ‖T (h (θ n ω) - J' (θ n ω - ϑ))‖ := by
    have h4 := T'.le_opNorm (T (h (θ n ω) - J' (θ n ω - ϑ)))
    rwa [apply_apply_of_mul_eq_one hT'T] at h4
  calc (√(γ (n + 1)))⁻¹ * ‖h (θ n ω) - J' (θ n ω - ϑ)‖
      ≤ (√(γ (n + 1)))⁻¹ * (‖T'‖ * ‖T (h (θ n ω) - J' (θ n ω - ϑ))‖) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = ‖T'‖ * ((√(γ (n + 1)))⁻¹ * ‖T (h (θ n ω) - J' (θ n ω - ϑ))‖) := by ring
    _ ≤ ‖T'‖ * (M₀ * |W n ω|) := mul_le_mul_of_nonneg_left (hM₀ n) (norm_nonneg _)
    _ = ‖T'‖ * M₀ * |W n ω| := (mul_assoc _ _ _).symm






theorem WeakFortConditions.linearize
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hcL : c / 2 < L) :
    FortConditions μ ℱ γ θ e
      (fun k ω => r₁ k ω +
        (h (θ (k - 1) ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ (k - 1) ω - ϑ)))
      r₂ (fun x => toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ)) ϑ J U D₁ D₂ B B' L where
  recursion := fun n ω => by
    refine (hF.recursion n ω).trans ?_
    change _ = θ n ω + γ (n + 1) • toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ) +
      γ (n + 1) • e (n + 1) ω + γ (n + 1) • (r₁ (n + 1) ω +
        (h (θ n ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)) + r₂ (n + 1) ω)
    module
  initial := hF.initial
  root := by simp
  measurable_field := ((toEuclideanCLM (n := m) (𝕜 := ℝ) J).continuous.comp
    (continuous_id.sub continuous_const)).measurable
  smooth := ((toEuclideanCLM (n := m) (𝕜 := ℝ) J).contDiff.comp
    (contDiff_id.sub contDiff_const)).contDiffAt
  gradient := ((toEuclideanCLM (n := m) (𝕜 := ℝ) J).hasFDerivAt.comp ϑ
    (hasFDerivAt_sub_const ϑ)).congr_fderiv (ContinuousLinearMap.comp_id _)
  hurwitz := hF.hurwitz
  adapted_increment := hF.adapted_increment
  memLp_increment := hF.memLp_increment
  increment := hF.increment
  measurable_events := hF.measurable_events
  moment := hF.moment
  tendsto_events := hF.tendsto_events
  tendsto_prob := hF.tendsto_prob
  covariance := hF.covariance
  posDef := hF.posDef
  tendsto_D₁ := hF.tendsto_D₁
  measurable_D₂ := hF.measurable_D₂
  tendsto_D₂ := hF.tendsto_D₂
  adapted_remainder := fun n => by
    have hθn : StronglyMeasurable[ℱ n] (θ n) := hF.stronglyMeasurable_state n
    have h1 : StronglyMeasurable[ℱ n] fun ω => h (θ n ω) :=
      (hF.measurable_field.comp hθn.measurable).stronglyMeasurable
    have h2 : StronglyMeasurable[ℱ n] fun ω =>
        toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ) :=
      (toEuclideanCLM (n := m) (𝕜 := ℝ) J).continuous.comp_stronglyMeasurable
        (hθn.sub stronglyMeasurable_const)
    have h3 : StronglyMeasurable[ℱ (n + 1)] fun ω => r₁ (n + 1) ω +
        (h (θ n ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)) + r₂ (n + 1) ω := by
      have e1 : (fun ω => r₁ (n + 1) ω +
          (h (θ n ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)) + r₂ (n + 1) ω) =
          fun ω => r₁ (n + 1) ω + r₂ (n + 1) ω +
            (h (θ n ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)) :=
        funext fun ω => add_right_comm _ _ _
      rw [e1]
      exact (hF.adapted_remainder n).add ((h1.sub h2).mono (ℱ.mono n.le_succ))
    exact h3
  measurable_remainder₂ := hF.measurable_remainder₂
  remainder₁ := fun i => by
    obtain ⟨W, hWi, hW0, hWle⟩ :=
      hF.exists_dominating_linearization hγpos hγ0 hγsum hratio hcL i
    obtain ⟨bb, z, hbb, hz, hz0, hrz⟩ := hF.remainder₁ i
    have hx (n : ℕ) : AEStronglyMeasurable (fun ω => (√(γ (n + 1)))⁻¹ •
        (r₁ (n + 1) ω + (h (θ n ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)))) μ := by
      have hθn : StronglyMeasurable (θ n) := (hF.stronglyMeasurable_state n).mono (ℱ.le n)
      have h1 : AEStronglyMeasurable (r₁ (n + 1)) μ :=
        (((hF.adapted_remainder n).mono (ℱ.le (n + 1))).aestronglyMeasurable.sub
          (hF.measurable_remainder₂ n)).congr (.of_forall fun ω => add_sub_cancel_right _ _)
      have h2 : StronglyMeasurable fun ω => h (θ n ω) :=
        (hF.measurable_field.comp hθn.measurable).stronglyMeasurable
      have h3 : StronglyMeasurable fun ω =>
          toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ) :=
        (toEuclideanCLM (n := m) (𝕜 := ℝ) J).continuous.comp_stronglyMeasurable
          (hθn.sub stronglyMeasurable_const)
      exact (h1.add (h2.sub h3).aestronglyMeasurable).const_smul (√(γ (n + 1)))⁻¹
    have hW0' : Tendsto (fun n => ∫ ω, |(‖z n ω‖ + |W n ω|)| ∂μ) atTop (𝓝 0) := by
      have h1 := hz0.add hW0
      rw [add_zero] at h1
      refine h1.congr fun n => ?_
      rw [← integral_add (hz n).norm (hWi n).abs]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      exact (abs_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))).symm
    have hxW : ∀ᵐ ω ∂μ, ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i → ∃ M, ∀ n,
        ‖(√(γ (n + 1)))⁻¹ • (r₁ (n + 1) ω +
          (h (θ n ω) - toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)))‖ ≤
            M * |(‖z n ω‖ + |W n ω|)| := by
      filter_upwards [hbb, hrz, hWle] with ω h1 h2 h3 hωE
      obtain ⟨M₁, hM₁⟩ := h1
      obtain ⟨M₂, hM₂⟩ := h3 hωE
      refine ⟨max M₁ M₂, fun n => ?_⟩
      have h4 : ‖(√(γ (n + 1)))⁻¹ • r₁ (n + 1) ω‖ ≤ max M₁ M₂ * ‖z n ω‖ := by
        rw [h2 hωE n, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hM₁ n).trans (le_max_left _ _)) (norm_nonneg _)
      have h5 : ‖(√(γ (n + 1)))⁻¹ • (h (θ n ω) -
          toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ))‖ ≤ max M₁ M₂ * |W n ω| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
        exact (hM₂ n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)), smul_add, mul_add]
      exact (norm_add_le _ _).trans (add_le_add h4 h5)
    obtain ⟨b, z₁, hb, hz₁, hz₁0, hbz⟩ := exists_bounded_smul_of_norm_le hx
      (fun n => (hz n).norm.add (hWi n).abs) hW0' hxW
    exact ⟨b, z₁, hb, hz₁, hz₁0, hbz⟩
  remainder₂ := hF.remainder₂







theorem tendstoInDistribution_of_weakFortConditions_of_ratio
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hcL : c / 2 < L) (hV : V * Jᵀ + J * V + c • V = -U) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) :=
  tendstoInDistribution_of_fortConditions_of_ratio
    (hF.linearize hγpos hγ0 hγsum hratio hcL) hγpos hγ0 hγsum hratio hcL (fun _ => rfl) hV





theorem tendstoInDistribution_of_weakFortConditions_of_C4a
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγdiv : ¬Summable fun k => γ (k + 1))
    (hγsq : Summable fun k => γ (k + 1) ^ 2)
    (hγlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / γ (k + 1)) atTop (𝓝 0))
    (hV : V * Jᵀ + J * V = -U) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hγ0 := tendsto_zero_of_summable_sq hγsq
  have hcL : (0 : ℝ) / 2 < L := by
    rw [zero_div]
    exact hF.hurwitz.1
  exact tendstoInDistribution_of_fortConditions_of_C4a
    (hF.linearize hγpos hγ0
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (hγpos k).le).1 hγdiv)
      (tendsto_ratio_of_tendsto_log hγpos hγ0 hγlog) hcL)
    hγpos hγdiv hγsq hγlog (fun _ => rfl) hV






theorem tendstoInDistribution_of_weakFortConditions_of_C4b {γs : ℝ}
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : WeakFortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγdiv : ¬Summable fun k => γ (k + 1))
    (hγsq : Summable fun k => γ (k + 1) ^ 2)
    (hγlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / (γ (k + 1) / γs)) atTop (𝓝 1))
    (hγs : 1 / (2 * L) < γs)
    (hV : V * (1 + (2 * γs) • Jᵀ) + (1 + (2 * γs) • J) * V = -((2 * γs) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hL := hF.hurwitz.1
  have hL2 : (0 : ℝ) < 2 * L := mul_pos two_pos hL
  have hγs0 : 0 < γs := lt_trans (div_pos one_pos hL2) hγs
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
  exact tendstoInDistribution_of_fortConditions_of_C4b
    (hF.linearize hγpos hγ0
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (hγpos k).le).1 hγdiv)
      (tendsto_ratio_of_tendsto_log hγpos hγ0 hlog) hcL)
    hγpos hγdiv hγsq hγlog hγs (fun _ => rfl) hV





theorem tendstoInDistribution_fort_C4a
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγdiv : ¬Summable fun k => γ (k + 1))
    (hγsq : Summable fun k => γ (k + 1) ^ 2)
    (hγlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / γ (k + 1)) atTop (𝓝 0))
    (hV : V * Jᵀ + J * V = -U) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) :=
  tendstoInDistribution_of_weakFortConditions_of_C4a hF.weak hγpos hγdiv hγsq hγlog hV





theorem tendstoInDistribution_fort_C4b {γs : ℝ}
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortConditions μ ℱ γ θ e r₁ r₂ h ϑ J U D₁ D₂ B B' L)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγdiv : ¬Summable fun k => γ (k + 1))
    (hγsq : Summable fun k => γ (k + 1) ^ 2)
    (hγlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / (γ (k + 1) / γs)) atTop (𝓝 1))
    (hγs : 1 / (2 * L) < γs)
    (hV : V * (1 + (2 * γs) • Jᵀ) + (1 + (2 * γs) • J) * V = -((2 * γs) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) :=
  tendstoInDistribution_of_weakFortConditions_of_C4b hF.weak hγpos hγdiv hγsq hγlog hγs hV









theorem tendstoInDistribution_fort_of_fortHypotheses
    {Q : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {γs : ℝ}
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs)
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ n, MemLp (e (n + 1)) 2 μ)
    (hmom : ∀ i, ∃ τ : ℝ, 0 < τ ∧
      ∃ M : ℝ≥0, ∀ k, ∫⁻ ω in B i k, ‖e (k + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hD₂ : ∀ k, AEStronglyMeasurable (D₂ k) μ)
    (hD₂i : ∀ i, ∀ᶠ n in atTop, IntegrableOn (fun ω => ∑ k ∈ Icc 1 n, D₂ k ω) (B' i) μ)
    (hr₂ : ∀ n, AEStronglyMeasurable (r₂ (n + 1)) μ)
    (hV : V * (1 + (2 * γs) • Jᵀ) + (1 + (2 * γs) • J) * V = -((2 * γs) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) :=
  tendstoInDistribution_fort_C4b
    (fortConditions_of_fortHypotheses hF hθ0 he2 hmom hD₂ hD₂i hr₂) hF.steps_pos hF.steps_diverge
    hF.steps_square hF.steps_ratio hF.gain hV

end Fort

end CovarianceLoss.ExternalLimit
