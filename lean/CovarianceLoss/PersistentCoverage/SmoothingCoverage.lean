import CovarianceLoss.ExternalLimit.SamplingLimit
import CovarianceLoss.PersistentCoverage.PluginShape

















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open CovarianceLoss.ExternalLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  (S : PersistentSmoother E) {p : openSimplex E} {a : ℝ} {U : Matrix E m ℝ} {V : Matrix m m ℝ}

 
theorem existsUnique_samplingCovariance
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    ∃! V : Matrix m m ℝ, lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U :=
  stable_unique _ _ (lyapunovShift_spectrum_re hA)

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E] [Nonempty m]
  (ha : 0 < a) (q₀ : openSimplex E)







theorem persistent_scalar_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {f : E → ℝ} (hf : ∃ i j, f i ≠ f j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (((Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f)) = (Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
          (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) ↔ S.kernel p *ᵥ f = f) ∧
      ((Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f)) = ∑ i, (p : EuclideanSpace ℝ E) i *
          (f i - ∑ j, (p : EuclideanSpace ℝ E) j * f j) ^ 2 ↔ S.kernel p *ᵥ f = f)) ∧
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        ((S.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))))) ∧
    limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))) ≤ 1 - α ∧
    (limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))) = 1 - α ↔ S.kernel p *ᵥ f = f) ∧
    ((S.kernel p).IsIrreducible → limitCoverage α ((Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance
        (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) /
          (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))) < 1 - α) := by
  have hK := S.rowStochastic p
  exact ⟨(scalar_calibration p.2.1 p.2.2 (fun i j => nonneg_of_mem_rowStochastic hK)
      (sum_row_of_mem_rowStochastic hK) (S.invariant p) hU hP hA hV hf).2,
    contrast_coverage S ha q₀ hcont hU hP hA hV hq
      (tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA hV hq) hf hα,
    contrast_limitCoverage S hU hP hA hV hf hα⟩




theorem persistent_eigenfunction_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {f : E → ℝ} (hf : ∃ i j, f i ≠ f j) {β : ℝ} (hβ : S.kernel p *ᵥ f = β • f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        ((S.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (2 * β - 1))) := by
  obtain ⟨V, hV, -⟩ := existsUnique_samplingCovariance S hA
  exact eigenfunction_coverage S ha q₀ hcont hU hP hA hV hq
    (tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA hV hq) hf hβ hα




theorem persistent_ball_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (hG : (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U).IsHermitian)
      (hH : V.IsHermitian),
      ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
          (fun n x => n * (S.rule ha q₀).credibleRadius (coordinate E) α n x ^ 2)
          (lawQuantile (weightedChiSq hG.eigenvalues) (1 - α)) ∧
        Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
          {ω | (p : EuclideanSpace ℝ E) ∈
            (S.rule ha q₀).credibleBall (coordinate E) α n (samplePrefix n ω)}) atTop
          (𝓝 ((weightedChiSq hH.eigenvalues).real
            (Set.Iic (lawQuantile (weightedChiSq hG.eigenvalues) (1 - α))))) ∧
        (weightedChiSq hH.eigenvalues).real
          (Set.Iic (lawQuantile (weightedChiSq hG.eigenvalues) (1 - α))) ≤ 1 - α ∧
        ((weightedChiSq hH.eigenvalues).real
          (Set.Iic (lawQuantile (weightedChiSq hG.eigenvalues) (1 - α))) < 1 - α ↔
            S.kernel p ≠ 1) :=
  euclidean_ball_coverage S ha q₀ hcont hU hP hA hV hq
    (tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA hV hq) hα





theorem persistent_ellipsoid_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {M : ∀ n, (Fin n → E) → Matrix m m ℝ} (hpd : ∀ n, 0 < n → ∀ x, (M n x).PosDef)
    (hM : ∀ i j, ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E)) (fun n x => M n x i j)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U i j))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
        (ellipsoidQuantile (S.rule ha q₀) U M α)
        (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α)) ∧
      (∀ n x, 1 - α ≤ (continuation ((S.rule ha q₀).future n) x).real
        {y | terminalVec (S.rule ha q₀) n x y ∈ continuationEllipsoid (S.rule ha q₀) U M α n x}) ∧
      ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
        (fun n x => (continuation ((S.rule ha q₀).future n) x).real
          {y | terminalVec (S.rule ha q₀) n x y ∈
            continuationEllipsoid (S.rule ha q₀) U M α n x}) (1 - α) ∧
      ∃ hN : (normalizedCovariance (tangentContinuationCovariance (p : EuclideanSpace ℝ E)
          (S.kernel p) U) V).IsHermitian,
        (∀ j, 1 ≤ hN.eigenvalues j) ∧
        Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
          {ω | (p : EuclideanSpace ℝ E) ∈
            continuationEllipsoid (S.rule ha q₀) U M α n (samplePrefix n ω)}) atTop
          (𝓝 ((weightedChiSq hN.eigenvalues).real
            (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))))) ∧
        (weightedChiSq hN.eigenvalues).real
          (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))) ≤ 1 - α ∧
        ((weightedChiSq hN.eigenvalues).real
          (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))) < 1 - α ↔
            S.kernel p ≠ 1) :=
  ellipsoid_coverage S ha q₀ hcont hU hP hA hV hq
    (tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA hV hq) hpd hM hα



theorem persistent_pluginEllipsoid_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ hN : (normalizedCovariance (tangentContinuationCovariance (p : EuclideanSpace ℝ E)
        (S.kernel p) U) V).IsHermitian,
      (∀ j, 1 ≤ hN.eigenvalues j) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈ continuationEllipsoid (S.rule ha q₀) U
          (fun n x => pluginShape S ha q₀ U n x) α n (samplePrefix n ω)}) atTop
        (𝓝 ((weightedChiSq hN.eigenvalues).real
          (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))))) ∧
      (weightedChiSq hN.eigenvalues).real
        (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))) ≤ 1 - α ∧
      ((weightedChiSq hN.eigenvalues).real
        (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))) < 1 - α ↔
          S.kernel p ≠ 1) :=
  pluginEllipsoid_coverage S ha q₀ hcont hU hP hA hV hq
    (tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA hV hq) hα

end CovarianceLoss.PersistentCoverage
