import CovarianceLoss.LocalizedSampling.BergerLimit
import CovarianceLoss.LocalizedSampling.FabianHypotheses
import CovarianceLoss.LocalizedSampling.FortHypotheses
import CovarianceLoss.LocalizedSampling.SamplingDisplay














namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.ExternalLimit
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ} {U : Matrix E m ℝ}
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)

 
theorem ae_tendsto_tangentScheme_drift (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun k => (tangentScheme S ha q₀ p hU hP).drift k ω) atTop
        (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U))) := by
  filter_upwards [ae_tendsto_tangentGain S ha q₀ p hcont hq (U := U)] with ω hω
  have h1 : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
    (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (h1.tendsto _).comp hω

 
theorem ae_tendsto_tangentScheme_state (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun k => (tangentScheme S ha q₀ p hU hP).state k ω) atTop (𝓝 0) := by
  filter_upwards [hq] with ω hω
  have h1 := ((tangentCoord U).continuous.tendsto _).comp (hω.sub_const (p : EuclideanSpace ℝ E))
  rw [sub_self, map_zero] at h1
  exact h1



theorem fabian_sampling (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) (hsymm : (tangentGain (S.kernel p) U).IsSymm)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∃ (P : Matrix m m ℝ) (d : m → ℝ), FabianHypotheses
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (previous (prefixFiltration E)) 1 1 (tangentScheme S ha q₀ p hU hP).shiftedState
      (tangentScheme S ha q₀ p hU hP).shiftedNoise (fun _ _ => 0)
      (tangentScheme S ha q₀ p hU hP).shiftedDrift (fun _ _ => 1)
      (tangentNoiseCovariance S ha q₀ p hU hP hcont hq).shiftedCov (tangentGain (S.kernel p) U) 1
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U) P 0 d :=
  Scheme.exists_fabianHypotheses (tangentNoiseCovariance S ha q₀ p hU hP hcont hq) ha.le hsymm hA
    (ae_tendsto_tangentScheme_drift S ha q₀ p hU hP hcont hq)



theorem berger_sampling (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) {ρ ρ' : ℝ} (hρ : 1 / 2 < ρ) (hρρ' : ρ < ρ')
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), ρ' < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∃ (G : Matrix m m ℝ) (T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (h : T' * T = 1),
      G.PosDef ∧ T * T' = 1 ∧ (∀ x, ‖T x‖ = gNorm G x.ofLp) ∧
      BergerModel (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) 1 0 ρ
        ((tangentScheme S ha q₀ p hU hP).conj T T' h).shiftedState
        ((tangentScheme S ha q₀ p hU hP).conj T T' h).shiftedNoise (fun _ _ => 0)
        ((tangentScheme S ha q₀ p hU hP).conj T T' h).shiftedDrift
        (T * toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U) * T') ∧
      BergerArray (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
        (prefixFiltration E) ((tangentScheme S ha q₀ p hU hP).conj T T' h).shiftedNoise
        (T * toEuclideanCLM (n := m) (𝕜 := ℝ)
          (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U) * star T) :=
  Scheme.exists_bergerHypotheses (tangentNoiseCovariance S ha q₀ p hU hP hcont hq) ha.le hρ hρρ' hA
    (ae_tendsto_tangentScheme_drift S ha q₀ p hU hP hcont hq)
    (posDef_tangentContinuationCovariance S p hU hP fun z hz => by linarith [hA z hz])

omit [MeasurableSpace E] [MeasurableSingletonClass E] in



theorem berger_limit_sampling
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    {V : Matrix m m ℝ}
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → EuclideanSpace ℝ m}
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) W)
    (u : EuclideanSpace ℝ m) :
    ∫ ω, ⟪u, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U)) W ω⟫ ∂P =
        0 ∧
      ∫ ω, ⟪u, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ)
        (tangentGain (S.kernel p) U)) W ω⟫ ^ 2 ∂P = u.ofLp ⬝ᵥ V *ᵥ u.ofLp :=
  moments_bergerLimit hW hA hV u




theorem fort_sampling [Nonempty m] (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∃ (B : ℕ → ℕ → Set (ℕ → E)) (B' : ℕ → Set (ℕ → E)) (L : ℝ), FortHypotheses
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) (prefixFiltration E)
      (fun k => (a + k)⁻¹) (tangentScheme S ha q₀ p hU hP).state
      (fun k => (tangentScheme S ha q₀ p hU hP).noise (k - 1))
      (fun k ω => (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U) -
        (tangentScheme S ha q₀ p hU hP).drift (k - 1) ω)
          ((tangentScheme S ha q₀ p hU hP).state (k - 1) ω)) (fun _ _ => 0)
      (toEuclideanCLM (n := m) (𝕜 := ℝ) (-tangentGain (S.kernel p) U)) 0
      (-tangentGain (S.kernel p) U)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
      (tangentNoiseCovariance S ha q₀ p hU hP hcont hq).cov
      (fun k ω => (tangentNoiseCovariance S ha q₀ p hU hP hcont hq).cov k ω -
        toEuclideanCLM (n := m) (𝕜 := ℝ)
          (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U))
      (fun _ _ => 0) B B' L 1 :=
  Scheme.exists_fortHypotheses (tangentNoiseCovariance S ha q₀ p hU hP hcont hq) ha.le hA
    (ae_tendsto_tangentScheme_drift S ha q₀ p hU hP hcont hq)
    (posDef_tangentContinuationCovariance S p hU hP hA)
    (ae_tendsto_tangentScheme_state S ha q₀ p hU hP hq)

end CovarianceLoss.LocalizedSampling
