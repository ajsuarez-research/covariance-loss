import CovarianceLoss.PersistentCoverage.ContinuationEllipsoid
import CovarianceLoss.PersistentCoverage.ContrastCoverage
import CovarianceLoss.PersistentCoverage.EllipsoidLimits






















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

 
theorem scaled_radius_sq {E : Type*} [MeasurableSpace E] {P : Measure E} {ρ : ∀ n, (Fin n → E) → ℝ} {r : ℝ}
    (h : ConvergesInProbability P (fun n x => √n * ρ n x) r) :
    ConvergesInProbability P (fun n x => n * ρ n x ^ 2) (r ^ 2) := by
  have h1 := h.comp₂ h (φ := fun z => z.1 * z.2) (by fun_prop)
  refine h1.congr (fun n x => ?_) (pow_two r).symm
  have h2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  linear_combination ρ n x ^ 2 * h2

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {U : Matrix E m ℝ} {V : Matrix m m ℝ}

section Order

variable (S : PersistentSmoother E) {p : openSimplex E}



theorem continuation_order [Nonempty E] [Nonempty m] (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U) :
    (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U).PosDef ∧
      (V - tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U).PosSemidef ∧
      (V ≠ tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U ↔
        S.kernel p ≠ 1) := by
  have hK := S.rowStochastic p
  obtain ⟨hVS, hSG, h1, h2, h3⟩ := sampling_resampling_covariance_order_simplex p.2.1 p.2.2
    (fun i j => nonneg_of_mem_rowStochastic hK) (sum_row_of_mem_rowStochastic hK) (S.invariant p)
    hU hP hA hV
  refine ⟨?_, ?_, not_congr (h1.trans (h2.trans h3))⟩
  · have h4 := (tangentCovariance_posDef p.2.1 p.2.2 hU
      (tangent_transpose_mul_ones hU hP)).mul_mul_conjTranspose_same
      (B := tangentGain (S.kernel p) U)
      (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2
        (det_ne_zero_of_gain_stable hA).isUnit))
    rwa [conjTranspose_eq_transpose_of_trivial] at h4
  · have h4 := hVS.add hSG
    rwa [sub_add_sub_cancel] at h4

 
theorem vanishes_wassersteinTwo_tangentLaw [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ}
    (ha : 0 < a) (q₀ : openSimplex E) (hcont : ContinuousAt S.kernel p)
    (hP : U * Uᵀ = simplexProjector E)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E)) fun n x =>
      wassersteinTwo (tangentLaw (S.rule ha q₀) U n x) (multivariateGaussian 0
        (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) := by
  refine vanishesInProbability_of_ae_prefix (fun n => measurable_of_countable _) ?_
  filter_upwards [conditional_continuation_limit S ha q₀ hcont hP hq] with ω hω
  refine hω.congr fun n => ?_
  simp only [tangentLaw, S.stateVec_rule]

end Order

section Coverage

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E] [Nonempty m]
  (S : PersistentSmoother E) {p : openSimplex E} {a : ℝ} (ha : 0 < a) (q₀ : openSimplex E)

 
theorem euclidean_ball_limits {G : Matrix m m ℝ} (hG : G.PosDef) (hVp : V.PosDef)
    (hP : U * Uᵀ = simplexProjector E)
    (hW : VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E)) fun n x =>
      wassersteinTwo (tangentLaw (S.rule ha q₀) U n x) (multivariateGaussian 0 G))
    (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
        (fun n x => √n * (S.rule ha q₀).credibleRadius (coordinate E) α n x)
        (normQuantile (multivariateGaussian 0 G) α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈
          (S.rule ha q₀).credibleBall (coordinate E) α n (samplePrefix n ω)}) atTop
        (𝓝 (normCDF (multivariateGaussian 0 V) (normQuantile (multivariateGaussian 0 G) α))) := by
  have hop (n : ℕ) (x : Fin n → E) : ∫ y, coordFeature U y ∂((S.rule ha q₀).opinion n x) =
      tangentCoord U (S.state ha q₀ n x) := integral_coordFeature_vecLaw U _
  have hW' : VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E)) fun n x =>
      wassersteinTwo ((S.rule ha q₀).scaledFeatureLaw (coordFeature U) n x :
        Measure (EuclideanSpace ℝ m)) (multivariateGaussian 0 G) := by
    simp only [tangentLaw, S.stateVec_rule] at hW
    simpa only [scaledFeatureLaw_coordFeature] using hW
  obtain ⟨h1, h2⟩ := credibleBall_coverage_limit (R := S.rule ha q₀)
    (P := vecLaw (p : EuclideanSpace ℝ E)) (Φ := coordFeature U) integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef hG) integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef hVp) (stronglyMeasurable_coordFeature U) hα hW' (by
      simpa only [hop, integral_coordFeature_vecLaw, ← map_sub] using hZ)
  simp only [← credibleRadius_coordinate (S.rule ha q₀) ha hP] at h1
  refine ⟨convergesInProbability_iff.2 h1, h2.congr fun n => ?_⟩
  congr 1
  ext ω
  have h3 : ‖tangentCoord U (p : EuclideanSpace ℝ E) -
      tangentCoord U (S.state ha q₀ n (samplePrefix n ω))‖ =
      ‖(p : EuclideanSpace ℝ E) - S.state ha q₀ n (samplePrefix n ω)‖ := by
    rw [← map_sub]
    exact norm_tangentCoord hP (sum_sub_openSimplex _ _)
  have h4 : ∫ y, coordinate E y ∂((S.rule ha q₀).opinion n (samplePrefix n ω)) =
      (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) := by
    rw [integral_coordinate]
    exact S.stateVec_rule ha q₀ n _
  change ‖∫ y, coordFeature U y ∂(vecLaw (p : EuclideanSpace ℝ E)) -
      ∫ y, coordFeature U y ∂((S.rule ha q₀).opinion n (samplePrefix n ω))‖ ≤
        (S.rule ha q₀).credibleRadius (coordFeature U) α n (samplePrefix n ω) ↔
    ‖(p : EuclideanSpace ℝ E) -
      ∫ y, coordinate E y ∂((S.rule ha q₀).opinion n (samplePrefix n ω))‖ ≤
        (S.rule ha q₀).credibleRadius (coordinate E) α n (samplePrefix n ω)
  rw [credibleRadius_coordinate _ ha hP, hop, integral_coordFeature_vecLaw, h3, h4]






theorem euclidean_ball_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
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
            S.kernel p ≠ 1) := by
  obtain ⟨hG, hVG, hne⟩ := continuation_order S hU hP hA hV
  have hVp : V.PosDef := by
    have h1 := hG.posSemidef_add hVG
    rwa [sub_add_cancel] at h1
  obtain ⟨h1, h2⟩ := euclidean_ball_limits S ha q₀ hG hVp hP
    (vanishes_wassersteinTwo_tangentLaw S ha q₀ hcont hP hq) hZ hα
  obtain ⟨h3, h4⟩ := weightedChiSq_le hG hVG hG.isHermitian hVp.isHermitian hα
  rw [normCDF_normQuantile_eq_weightedChiSq hG hVp.posSemidef hG.isHermitian hVp.isHermitian hα]
    at h2
  refine ⟨hG.isHermitian, hVp.isHermitian, ?_, h2, h3, h4.trans hne⟩
  rw [lawQuantile_weightedChiSq hG.posSemidef hα]
  exact scaled_radius_sq h1









theorem ellipsoid_coverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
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
            S.kernel p ≠ 1) := by
  obtain ⟨hG, hVG, hne⟩ := continuation_order S hU hP hA hV
  have hVp : V.PosSemidef := by
    have h1 := hVG.add hG.posSemidef
    rwa [sub_add_cancel] at h1
  have hp : massVec (vecLaw (p : EuclideanSpace ℝ E)) = p := massVec_vecLaw fun j => (p.2.1 j).le
  have hZ' : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
      ((S.rule ha q₀).stateVec n (samplePrefix n ω) - massVec (vecLaw (p : EuclideanSpace ℝ E))))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V) := by
    simp only [hp, S.stateVec_rule]
    exact hZ
  obtain ⟨h1, h2, h3⟩ := whitened_limits hG hVG
    (vanishes_wassersteinTwo_tangentLaw S ha q₀ hcont hP hq) hZ' hpd hM hα
  have hN := posSemidef_normalizedCovariance hVp
    (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
  have hN1 := posSemidef_normalizedCovariance_sub_one hG hVG
  obtain ⟨h4, h5⟩ := weightedChiSq_le_of_one hN1 hN.isHermitian hα
  have h6 := ellipsoid_coverage_tendsto hpd hα h2
  rw [normCDF_eq_weightedChiSq hN (normQuantile_nonneg _ _), ← lawQuantile_chiSq hα, hp] at h6
  refine ⟨?_, fun n x => one_sub_le_content_ellipsoid _ U M ha hα n x,
    ellipsoid_content_tendsto ha hpd hα h3, hN.isHermitian,
    one_le_eigenvalues hN.isHermitian hN1, h6, h4,
    h5.trans ((not_congr (normalizedCovariance_eq_one_iff hG)).trans hne)⟩
  rw [lawQuantile_chiSq hα]
  exact ellipsoidQuantile_tendsto hpd hα h1

end Coverage

end CovarianceLoss.PersistentCoverage
