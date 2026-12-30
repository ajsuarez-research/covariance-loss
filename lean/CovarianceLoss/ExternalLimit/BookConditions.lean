import CovarianceLoss.ExternalLimit.BenvenisteTheorem
import CovarianceLoss.ExternalLimit.ConditionalKernel




































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix CovarianceLoss.CovarianceOrder
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Moments

variable {Ω E 𝒳 : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace 𝒳]
  {κ : Kernel E 𝒳}

 
theorem lintegral_first_observation [IsMarkovKernel κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ₀ : Ω → E} {X₁ : Ω → 𝒳} (hlaw : HasCondDistrib X₁ θ₀ κ μ) (hθ : Measurable θ₀) {a : E}
    (ha : ∀ᵐ ω ∂μ, θ₀ ω = a) {F : 𝒳 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X₁ ω) ∂μ = ∫⁻ y, F y ∂κ a := by
  have h1 := lintegral_comp_of_hasCondDistrib hlaw hθ (F := fun p => F p.2)
    (hF.comp measurable_snd)
  have h2 : ∫⁻ ω, ∫⁻ y, F y ∂κ (θ₀ ω) ∂μ = ∫⁻ _, ∫⁻ y, F y ∂κ a ∂μ :=
    lintegral_congr_ae (ha.mono fun ω hω => by simp only [hω])
  calc ∫⁻ ω, F (X₁ ω) ∂μ = ∫⁻ ω, ∫⁻ y, F y ∂κ (θ₀ ω) ∂μ := h1
    _ = ∫⁻ y, F y ∂κ a := by rw [h2, lintegral_const, measure_univ, mul_one]

variable [NormedAddCommGroup 𝒳]

 
theorem moment_of_start [BorelSpace 𝒳] [IsMarkovKernel κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ₀ : Ω → E} {X₁ : Ω → 𝒳} (hlaw : HasCondDistrib X₁ θ₀ κ μ) (hθ : Measurable θ₀) {a : E}
    {Q : Set E} (haQ : a ∈ Q) (ha : ∀ᵐ ω ∂μ, θ₀ ω = a) {q : ℝ} {K : ℝ≥0}
    (hA5 : ∫⁻ ω, (θ₀ ⁻¹' Q).indicator (fun ω => 1 + ‖X₁ ω‖ₑ ^ q) ω ∂μ ≤ K) :
    ∫⁻ y, (1 + ‖y‖ₑ ^ q) ∂κ a ≤ K := by
  have h1 := lintegral_first_observation hlaw hθ ha (F := fun y => 1 + ‖y‖ₑ ^ q)
    (measurable_const.add (measurable_eNorm.pow_const q))
  rw [← h1]
  refine le_trans (le_of_eq ?_) hA5
  refine lintegral_congr_ae (ha.mono fun ω hω => ?_)
  have h2 : ω ∈ θ₀ ⁻¹' Q := by
    rw [Set.mem_preimage, hω]
    exact haQ
  show 1 + ‖X₁ ω‖ₑ ^ q = (θ₀ ⁻¹' Q).indicator (fun ω => 1 + ‖X₁ ω‖ₑ ^ q) ω
  rw [Set.indicator_of_mem h2]



theorem moment_of_growth {G : Type*} [NormedAddCommGroup G] {H : E × 𝒳 → G} {Q : Set E}
    {C K : ℝ≥0} {q₁ τ : ℝ} (hτ : 0 < τ)
    (hA3 : ∀ x ∈ Q, ∀ y, ‖H (x, y)‖ₑ ≤ C * (1 + ‖y‖ₑ ^ q₁))
    (hA5 : ∀ x ∈ Q, ∫⁻ y, (1 + ‖y‖ₑ ^ (q₁ * (2 + τ))) ∂κ x ≤ K) :
    ∀ x ∈ Q, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤
      ((C : ℝ≥0∞) ^ (2 + τ) * 2 ^ (2 + τ - 1) * K).toNNReal := by
  intro x hx
  have hp : (0 : ℝ) ≤ 2 + τ := by linarith
  have hC : (C : ℝ≥0∞) ^ (2 + τ) * 2 ^ (2 + τ - 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hC ENNReal.coe_ne_top)]
  calc ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x
      ≤ ∫⁻ y, (C : ℝ≥0∞) ^ (2 + τ) * 2 ^ (2 + τ - 1) * (1 + ‖y‖ₑ ^ (q₁ * (2 + τ))) ∂κ x := by
        refine lintegral_mono fun y => ?_
        calc ‖H (x, y)‖ₑ ^ (2 + τ) ≤ (C * (1 + ‖y‖ₑ ^ q₁)) ^ (2 + τ) :=
              ENNReal.rpow_le_rpow (hA3 x hx y) hp
          _ = (C : ℝ≥0∞) ^ (2 + τ) * (1 + ‖y‖ₑ ^ q₁) ^ (2 + τ) :=
              ENNReal.mul_rpow_of_nonneg _ _ hp
          _ ≤ (C : ℝ≥0∞) ^ (2 + τ) *
                (2 ^ (2 + τ - 1) * (1 ^ (2 + τ) + (‖y‖ₑ ^ q₁) ^ (2 + τ))) := by
              gcongr
              exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)
          _ = (C : ℝ≥0∞) ^ (2 + τ) * 2 ^ (2 + τ - 1) * (1 + ‖y‖ₑ ^ (q₁ * (2 + τ))) := by
              rw [ENNReal.one_rpow, ← ENNReal.rpow_mul, mul_assoc]
    _ = (C : ℝ≥0∞) ^ (2 + τ) * 2 ^ (2 + τ - 1) *
          ∫⁻ y, (1 + ‖y‖ₑ ^ (q₁ * (2 + τ))) ∂κ x := lintegral_const_mul' _ _ hC
    _ ≤ (C : ℝ≥0∞) ^ (2 + τ) * 2 ^ (2 + τ - 1) * K := by
        gcongr
        exact hA5 x hx

end Moments

section Book

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m k : Type*} [Fintype m] [DecidableEq m]
  [Nonempty m] [Fintype k] {κ : Kernel (EuclideanSpace ℝ m) (EuclideanSpace ℝ k)}
  [IsMarkovKernel κ] {H : EuclideanSpace ℝ m × EuclideanSpace ℝ k → EuclideanSpace ℝ m}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ m}
  {X : ℕ → Ω → EuclideanSpace ℝ k} {ϑ : EuclideanSpace ℝ m} {J : Matrix m m ℝ} {α : ℝ}





theorem tendstoInDistribution_kernelRecursion_of_growth {ℱ : Filtration ℕ m₀}
    (hθ : ∀ n, Measurable[ℱ n] (θ n)) (hX : ∀ n, Measurable (X n)) (hH : Measurable H)
    (hrec : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • H (θ n ω, X n ω))
    (hA2 : ∀ n A, MeasurableSet A →
      μ[(X n ⁻¹' A).indicator fun _ => (1 : ℝ) | ℱ n] =ᵐ[μ] fun ω => (κ (θ n ω)).real A)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hα : Tendsto (fun n => (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ)) atTop (𝓝 α))
    {Q : Set (EuclideanSpace ℝ m)} (hQ : Q ∈ 𝓝 ϑ) {C : ℝ≥0} {q₁ : ℝ} (hq₁ : 0 < q₁)
    (hA3 : ∀ x ∈ Q, ∀ y, ‖H (x, y)‖ₑ ≤ C * (1 + ‖y‖ₑ ^ q₁))
    (hA5 : ∀ q : ℝ, 0 < q → ∃ K : ℝ≥0, ∀ x ∈ Q, ∫⁻ y, (1 + ‖y‖ₑ ^ q) ∂κ x ≤ K)
    (h0 : meanField κ H ϑ = 0)
    (hJ : HasFDerivAt (meanField κ H) (toEuclideanCLM (n := m) (𝕜 := ℝ) J) ϑ)
    (hR : ContinuousAt (covField κ H) ϑ) (hpos : (covField κ H ϑ).PosDef)
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => μ) (multivariateGaussian 0 (limitCovariance α J (covField κ H ϑ))) := by
  obtain ⟨K, hK⟩ := hA5 (q₁ * (2 + 1)) (by positivity)
  exact tendstoInDistribution_kernelRecursion_of_ae (fun n => (hθ n).mono (ℱ.le n) le_rfl) hH hrec
    (hasCondDistrib_history_of_condExp_indicator hθ hX hA2) hγpos hγ0 hγsum hα one_pos
    (mem_of_superset hQ (moment_of_growth one_pos hA3 hK)) h0 hJ hs hR hpos hconv











theorem tendstoInDistribution_kernelRecursion_of_trajectory
    {P : EuclideanSpace ℝ k → EuclideanSpace ℝ m → Measure Ω}
    [∀ x a, IsProbabilityMeasure (P x a)] {ℱ : Filtration ℕ m₀}
    (hθ : ∀ n, Measurable[ℱ n] (θ n)) (hX : ∀ n, Measurable (X n)) (hH : Measurable H)
    (hrec : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • H (θ n ω, X n ω))
    (hstart : ∀ x a, ∀ᵐ ω ∂P x a, θ 0 ω = a)
    (hA2 : ∀ x a n A, MeasurableSet A →
      (P x a)[(X n ⁻¹' A).indicator fun _ => (1 : ℝ) | ℱ n] =ᵐ[P x a]
        fun ω => (κ (θ n ω)).real A)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hα : Tendsto (fun n => (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ)) atTop (𝓝 α))
    {Q : Set (EuclideanSpace ℝ m)} (hQ : Q ∈ 𝓝 ϑ) {C : ℝ≥0} {q₁ : ℝ} (hq₁ : 0 < q₁)
    (hA3 : ∀ b ∈ Q, ∀ y, ‖H (b, y)‖ₑ ≤ C * (1 + ‖y‖ₑ ^ q₁))
    (hA5 : ∀ q : ℝ, 0 < q → ∃ K : ℝ≥0, ∀ n x a,
      ∫⁻ ω, {ω | ∀ j ≤ n, θ j ω ∈ Q}.indicator (fun ω => 1 + ‖X n ω‖ₑ ^ q) ω ∂P x a ≤
        K * (1 + ‖x‖ₑ ^ q))
    (h0 : meanField κ H ϑ = 0)
    (hJ : HasFDerivAt (meanField κ H) (toEuclideanCLM (n := m) (𝕜 := ℝ) J) ϑ)
    (hR : ContinuousAt (covField κ H) ϑ) (hpos : (covField κ H ϑ).PosDef)
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0)
    (x : EuclideanSpace ℝ k) (a : EuclideanSpace ℝ m)
    (hconv : ∀ᵐ ω ∂P x a, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => P x a) (multivariateGaussian 0 (limitCovariance α J (covField κ H ϑ))) := by
  refine tendstoInDistribution_kernelRecursion_of_growth hθ hX hH hrec (hA2 x a) hγpos hγ0 hγsum
    hα hQ hq₁ hA3 (fun q hq => ?_) h0 hJ hR hpos hs hconv
  obtain ⟨K, hK⟩ := hA5 q hq
  refine ⟨K, fun b hb => ?_⟩
  have hlaw : HasCondDistrib (X 0) (θ 0) κ (P 0 b) :=
    hasCondDistrib_of_condExp_indicator (ℱ.le 0) (hθ 0) (hX 0) fun A hA => hA2 0 b 0 A hA
  refine moment_of_start hlaw ((hθ 0).mono (ℱ.le 0) le_rfl) hb (hstart 0 b) ?_
  have h1 := hK 0 0 b
  rw [eNorm_zero, ENNReal.zero_rpow_of_pos hq, add_zero, mul_one] at h1
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h1
  filter_upwards [hstart 0 b] with ω hω
  have h2 : ω ∈ θ 0 ⁻¹' Q := by
    rw [Set.mem_preimage, hω]
    exact hb
  have h3 : ω ∈ {ω | ∀ j ≤ 0, θ j ω ∈ Q} := fun j hj => by
    rw [Nat.le_zero.1 hj]
    exact h2
  rw [Set.indicator_of_mem h2, Set.indicator_of_mem h3]

end Book

end CovarianceLoss.ExternalLimit
