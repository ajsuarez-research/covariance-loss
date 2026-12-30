import CovarianceLoss.LocalizedSampling.TangentScheme
import CovarianceLoss.PersistentCoverage.ContrastSpace














namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.ExternalLimit
open scoped Topology RealInnerProductSpace Matrix.Norms.Frobenius

variable {m : Type*} [Fintype m] [DecidableEq m]



theorem exists_lyapunov_solution {B Γ : Matrix m m ℝ}
    (hs : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re) (hΓ : Γ.PosDef) :
    ∃ V : Matrix m m ℝ, V.PosDef ∧ (∀ W, B * W + W * Bᵀ = Γ ↔ W = V) ∧
      V = ∫ t : ℝ in Set.Ioi (0 : ℝ),
        NormedSpace.exp (t • (-B)) * Γ * NormedSpace.exp (t • (-Bᵀ)) := by
  obtain ⟨V, hV, hu⟩ := stable_unique B Γ hs
  exact ⟨V, posDef_of_lyapunov hs hV hΓ, fun W => ⟨fun h => hu W h, fun h => h ▸ hV⟩,
    stable_integral B V Γ hs hV⟩

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {a : ℝ} {S : Scheme μ ℱ (EuclideanSpace ℝ m) a} {A Γ : Matrix m m ℝ}



theorem exists_sampling_limit
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) (hΓ : Γ.PosDef) :
    ∃ V : Matrix m m ℝ, V.PosDef ∧
      (∀ W, lyapunovShift A * W + W * (lyapunovShift A)ᵀ = Γ ↔ W = V) ∧
      (V = ∫ t : ℝ in Set.Ioi (0 : ℝ), NormedSpace.exp (t • (-lyapunovShift A)) * Γ *
        NormedSpace.exp (t • (-(lyapunovShift A)ᵀ))) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • S.state n ω) atTop id
        (fun _ => μ) (multivariateGaussian 0 V) := by
  obtain ⟨V, hpos, hu, hint⟩ := exists_lyapunov_solution (lyapunovShift_spectrum_re hA) hΓ
  exact ⟨V, hpos, hu, hint,
    tendstoInDistribution_state C ha hA hlim ((hu V).2 rfl) hΓ.posSemidef⟩

end Scheme

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {a : ℝ} {U : Matrix E m ℝ}

 
theorem posDef_tangentContinuationCovariance (S : PersistentSmoother E) (p : openSimplex E)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U).PosDef := by
  have h := (tangentCovariance_posDef_openSimplex p hU hP).mul_mul_conjTranspose_same
    (B := tangentGain (S.kernel p) U)
    (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2
      (PersistentCoverage.det_ne_zero_of_gain_stable hA).isUnit))
  rwa [conjTranspose_eq_transpose_of_trivial] at h

variable [MeasurableSpace E] [MeasurableSingletonClass E]







theorem external_lyapunov_limit (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∃ V : Matrix m m ℝ, V.PosDef ∧
      (∀ W, lyapunovShift (tangentGain (S.kernel p) U) * W +
          W * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
        tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U ↔ W = V) ∧
      (V = ∫ t : ℝ in Set.Ioi (0 : ℝ),
        NormedSpace.exp (t • (-lyapunovShift (tangentGain (S.kernel p) U))) *
          tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U *
            NormedSpace.exp (t • (-(lyapunovShift (tangentGain (S.kernel p) U))ᵀ))) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
          ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
        atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
        (multivariateGaussian 0 V) := by
  obtain ⟨V, hpos, hu, hint⟩ := exists_lyapunov_solution (lyapunovShift_spectrum_re hA)
    (posDef_tangentContinuationCovariance S p hU hP hA)
  exact ⟨V, hpos, hu, hint,
    tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA ((hu V).2 rfl) hq⟩

end CovarianceLoss.LocalizedSampling
