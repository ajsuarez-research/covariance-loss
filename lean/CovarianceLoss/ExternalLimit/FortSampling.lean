import CovarianceLoss.ExternalLimit.FortTheorem
import CovarianceLoss.LocalizedSampling.EarlierTheorems



















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.LocalizedSampling
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {m : Type*} [Fintype m] [DecidableEq m]

 
theorem tendstoInDistribution_congr_measure {X Ω' : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {mΩ' : MeasurableSpace Ω'} {P P' : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y : ℕ → Ω → X} {Z : Ω' → X} (hP : P = P')
    (h : TendstoInDistribution Y atTop Z (fun _ => P) ν) :
    TendstoInDistribution Y atTop Z (fun _ => P') ν := by
  subst hP
  exact h

section Fort

variable [IsProbabilityMeasure μ] {θ e r₁ : ℕ → Ω → EuclideanSpace ℝ m}
  {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ϑ : EuclideanSpace ℝ m} {J U V : Matrix m m ℝ}
  {Q D₁ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L a : ℝ}




theorem tendstoInDistribution_sqrt_of_fortHypotheses
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ k, MemLp (e (k + 1)) 2 μ)
    (hbd : ∀ i, ∃ b, ∀ k, ∀ᵐ ω ∂μ, ω ∈ B i k → ‖e (k + 1) ω‖ ≤ b)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have h1 := tendstoInDistribution_of_fortHypotheses hF ha hlin hθ0 he2 hbd hV
  have hcancel (n : ℕ) : √(n : ℝ) / √(a + n) * √(a + n) = √(n : ℝ) := by
    rcases eq_or_ne (√(a + n)) 0 with h0 | h0
    · have h2 : a + n ≤ 0 := Real.sqrt_eq_zero'.1 h0
      have h3 : (n : ℝ) ≤ 0 := by linarith
      rw [h0, mul_zero, Real.sqrt_eq_zero'.2 h3]
    · rw [div_mul_cancel₀ _ h0]
  have hcn : Tendsto (fun n : ℕ => √(n : ℝ) / √(a + n)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (n + a)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop a
    have h3 := (Real.continuous_sqrt.tendsto 1).comp h2
    rw [Real.sqrt_one] at h3
    refine h3.congr fun n => ?_
    rw [Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg n), add_comm (n : ℝ) a]
  have hY : TendstoInMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})
      (fun (n : ℕ) (_ : Ω) => √(n : ℝ) / √(a + n)) atTop fun _ => 1 :=
    tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const) (.of_forall fun _ => hcn)
  have h3 := h1.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ m × ℝ => p.2 • p.1) (by fun_prop) hY fun n =>
      aemeasurable_const
  have h4 : TendstoInDistribution (fun (n : ℕ) (ω : Ω) =>
      (√(n : ℝ) / √(a + n)) • ((√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ))) atTop
      (fun x : EuclideanSpace ℝ m => (1 : ℝ) • x)
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})
      (multivariateGaussian 0 V) := h3
  have e1 : (fun (n : ℕ) (ω : Ω) =>
      (√(n : ℝ) / √(a + n)) • ((√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ))) =
        fun (n : ℕ) (ω : Ω) => √(n : ℝ) • (θ n ω - ϑ) := by
    funext n ω
    rw [smul_smul, Real.sqrt_inv, inv_inv, hcancel n]
  have e2 : (fun x : EuclideanSpace ℝ m => (1 : ℝ) • x) = id := funext fun x => one_smul ℝ x
  rw [e1, e2] at h4
  exact h4

end Fort

section Scheme

variable [IsProbabilityMeasure μ] {a : ℝ} {S : Scheme μ ℱ (EuclideanSpace ℝ m) a}
  {A Γ V : Matrix m m ℝ}






theorem tendstoInDistribution_state_of_fortHypotheses {r₁ : ℕ → Ω → EuclideanSpace ℝ m}
    {Q D₁ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
    {B' : ℕ → Set Ω} {L : ℝ}
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) S.state (fun k => S.noise (k - 1)) r₁
      (fun _ _ => 0) (toEuclideanCLM (n := m) (𝕜 := ℝ) (-A)) 0 (-A) Γ Q D₁ (fun _ _ => 0) B B' L
      1)
    (ha : 0 ≤ a) (hθ : ∀ᵐ ω ∂μ, Tendsto (fun k => S.state k ω) atTop (𝓝 0))
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • S.state n ω) atTop id (fun _ => μ)
      (multivariateGaussian 0 V) := by
  have hcond : cond μ {ω | Tendsto (fun q => S.state q ω) atTop (𝓝 0)} = μ := by
    have h2 : μ.restrict {ω | Tendsto (fun q => S.state q ω) atTop (𝓝 0)} = μ :=
      Measure.restrict_eq_self_of_ae_mem hθ
    have h3 : μ {ω | Tendsto (fun q => S.state q ω) atTop (𝓝 0)} = 1 := by
      rw [← Measure.restrict_apply_univ, h2, measure_univ]
    rw [ProbabilityTheory.cond, h3, h2, inv_one, one_smul]
  have hprob : IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => S.state q ω) atTop (𝓝 0)}) :=
    cond_isProbabilityMeasure (measure_tendsto_ne_zero_of_fortHypotheses hF)
  have h1 := tendstoInDistribution_sqrt_of_fortHypotheses hF ha (fun x => by rw [sub_zero])
    S.adapted_start (fun k => S.memLp_noise k 2)
    (fun _ => ⟨S.noiseBound, fun k => .of_forall fun ω _ => S.norm_noise_le k ω⟩)
    ((fort_covariance A Γ V).2 hV)
  have h2 := tendstoInDistribution_congr_measure hcond h1
  simpa only [sub_zero] using h2



theorem tendstoInDistribution_state_of_fort [Nonempty m]
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) (hΓ : Γ.PosDef)
    (hθ : ∀ᵐ ω ∂μ, Tendsto (fun k => S.state k ω) atTop (𝓝 0))
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • S.state n ω) atTop id (fun _ => μ)
      (multivariateGaussian 0 V) := by
  obtain ⟨B, B', L, hF⟩ := Scheme.exists_fortHypotheses C ha hs hlim hΓ hθ
  exact tendstoInDistribution_state_of_fortHypotheses hF ha hθ hV

end Scheme

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} {U : Matrix E m ℝ}







theorem tendstoInDistribution_sampling_of_fort [Nonempty m] (S : PersistentSmoother E) (ha : 0 < a)
    (q₀ p : openSimplex E) (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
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
  obtain ⟨B, B', L, hF⟩ := fort_sampling S ha q₀ p hcont hU hP hA hq
  exact tendstoInDistribution_state_of_fortHypotheses hF ha.le
    (ae_tendsto_tangentScheme_state S ha q₀ p hU hP hq) hV

end CovarianceLoss.ExternalLimit
