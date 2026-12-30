import CovarianceLoss.PersistentCoverage.EllipsoidCoverage










namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  (S : PersistentSmoother E) {p : openSimplex E} {a : ℝ} (ha : 0 < a) (q₀ : openSimplex E)



noncomputable def pluginShape (U : Matrix E m ℝ) (n : ℕ) (x : Fin n → E) : Matrix m m ℝ :=
  continuationCov (S.kernel (S.state ha q₀ n x)) (S.state ha q₀ n x : EuclideanSpace ℝ E) U +
    (n : ℝ)⁻¹ • 1

omit [Fintype m] in
 
theorem posDef_pluginShape (U : Matrix E m ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    (pluginShape S ha q₀ U n x).PosDef := by
  have h1 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  exact (PosDef.one.smul h1).posSemidef_add (continuationCov_posSemidef _ _ U)

 
theorem tendsto_pluginShape {U : Matrix E m ℝ} (hcont : ContinuousAt S.kernel p)
    (hP : U * Uᵀ = simplexProjector E) {ω : ℕ → E}
    (hω : Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop
      (𝓝 p)) :
    Tendsto (fun n => pluginShape S ha q₀ U n (samplePrefix n ω)) atTop
      (𝓝 (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) := by
  have h1 : Tendsto (fun n => S.state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) :=
    tendsto_subtype_rng.2 hω
  have h2 := (continuousAt_continuationCov S hcont U).tendsto.comp h1
  have h3 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (1 : Matrix m m ℝ)) atTop (𝓝 ((0 : ℝ) • 1)) :=
    tendsto_inv_atTop_nhds_zero_nat.smul_const _
  have h4 := h2.add h3
  rw [zero_smul, add_zero, continuationCov_eq_tangent _ p.2.2 hP] at h4
  exact h4

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem convergesInProbability_pluginShape {U : Matrix E m ℝ} (hcont : ContinuousAt S.kernel p)
    (hP : U * Uᵀ = simplexProjector E)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    (i j : m) : ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
      (fun n x => pluginShape S ha q₀ U n x i j)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U i j) := by
  refine vanishesInProbability_of_ae_prefix (fun n => measurable_of_countable _) ?_
  filter_upwards [hq] with ω hω
  have h1 := ((tendsto_pluginShape S ha q₀ hcont hP hω).apply_nhds i).apply_nhds j
  have h2 := (h1.sub_const (tangentContinuationCovariance (p : EuclideanSpace ℝ E)
    (S.kernel p) U i j)).abs
  rw [sub_self, abs_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rwa [ENNReal.ofReal_zero] at h3

variable [Nonempty E] [Nonempty m]





theorem pluginEllipsoid_coverage {U : Matrix E m ℝ} {V : Matrix m m ℝ}
    (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V))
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
  (ellipsoid_coverage S ha q₀ hcont hU hP hA hV hq hZ
    (fun _ hn x => posDef_pluginShape S ha q₀ U hn x)
    (convergesInProbability_pluginShape S ha q₀ hcont hP hq) hα).2.2.2

end CovarianceLoss.PersistentCoverage
