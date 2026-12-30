import CovarianceLoss.LocalizedSampling.EarlierTheorems
import CovarianceLoss.LocalizedSampling.VectorBrownian
import CovarianceLoss.LocalizedSampling.WienerIntegral
















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.ExternalLimit
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ} {U : Matrix E m ℝ}
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)




theorem tendstoInDistribution_bergerLimit_sampling (hcont : ContinuousAt S.kernel p)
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
  Scheme.tendstoInDistribution_bergerLimit (tangentNoiseCovariance S ha q₀ p hU hP hcont hq) ha.le
    hA (ae_tendsto_tangentScheme_drift S ha q₀ p hU hP hcont hq)
    (posDef_tangentContinuationCovariance S p hU hP hA).posSemidef hW hG




theorem tendstoInDistribution_wienerIntegral_sampling (hcont : ContinuousAt S.kernel p)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → EuclideanSpace ℝ m}
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P) {Y : Ω → EuclideanSpace ℝ m}
    (hY : ∀ u, IsWienerIntegral P W (fun s =>
      star (algPow (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U) - 1) s) u)
        fun ω => ⟪u, Y ω⟫) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop Y (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) P := by
  have h1 := tendstoInDistribution_bergerLimit_sampling S ha q₀ p hcont hU hP hA hq hW hG
  refine h1.congr (fun _ => .rfl) ?_
  have h2 : (fun ω => bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentGain (S.kernel p) U)) W ω - Y ω) =ᵐ[P] 0 := by
    refine ae_eq_zero_of_forall_inner (𝕜 := ℝ) fun u => ?_
    filter_upwards [(isWienerIntegral_bergerLimit_of_spectrum hW hA u).ae_eq hW (hY u)] with ω hω
    rw [inner_sub_right, hω, sub_self]
    rfl
  filter_upwards [h2] with ω hω using sub_eq_zero.1 hω




theorem exists_brownian_sampling (hcont : ContinuousAt S.kernel p)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ m),
      BrownianMoments (brownianLaw (Fin k)) (toEuclideanCLM (n := m) (𝕜 := ℝ)
        (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U))
          (vectorBrownian v) ∧
      IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => vectorBrownian v s) (brownianLaw (Fin k)) ∧
      (∀ ω, Continuous fun s => vectorBrownian v s ω) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
          ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
        atTop (bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U))
          (vectorBrownian v))
        (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
        (brownianLaw (Fin k)) := by
  obtain ⟨k, v, h1, h2, h3⟩ :=
    exists_vectorBrownian (posDef_tangentContinuationCovariance S p hU hP hA).posSemidef
  exact ⟨k, v, h1, h2, h3,
    tendstoInDistribution_bergerLimit_sampling S ha q₀ p hcont hU hP hA hq h1 h2⟩

end CovarianceLoss.LocalizedSampling
