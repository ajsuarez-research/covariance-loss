import CovarianceLoss.ExternalLimit.SamplingLimit
import CovarianceLoss.ExternalLimit.InnovationBound
import CovarianceLoss.LocalizedSampling.MatrixLimit

















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.ExternalLimit
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {a : ℝ} {U : Matrix E m ℝ}

omit [DecidableEq E] in
 
theorem norm_le_one_of_sum_eq_one {v : EuclideanSpace ℝ E} (h0 : ∀ i, 0 ≤ v i)
    (h1 : ∑ i, v i = 1) : ‖v‖ ≤ 1 := by
  refine (norm_le_l1 _).trans (le_of_eq ?_)
  rw [l1_apply, ← h1]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (h0 i)

variable (S : PersistentSmoother E)

omit [DecidableEq m] in


theorem norm_innovation_le (hP : U * Uᵀ = simplexProjector E) (p q : openSimplex E) (y : E) :
    ‖innovation U S p q y‖ ≤ 2 := by
  set v : EuclideanSpace ℝ E :=
    WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ (p : EuclideanSpace ℝ E).ofLp) with hv
  have hv0 (i : E) : 0 ≤ v i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (nonneg_of_mem_rowStochastic (S.rowStochastic q)) (p.2.1 j).le
  have hv1 : ∑ i, v i = 1 := (sum_transpose_mulVec_real (S.rowStochastic q) _).trans p.2.2
  have e : innovation U S p q y = tangentCoord U (S.row q y - v) := by
    unfold innovation
    congr 1
    refine WithLp.ofLp_injective 2 ?_
    simp only [WithLp.ofLp_sub, mulVec_sub, PersistentSmoother.row, hv]
    rfl
  have hs : ∑ i, (S.row q y - v) i = 0 := by
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, S.sum_row, hv1, sub_self]
  rw [e, norm_tangentCoord hP hs]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_le_one_of_sum_eq_one (S.row_nonneg q y) (S.sum_row q y)
  have h2 := norm_le_one_of_sum_eq_one hv0 hv1
  linarith

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem integral_innovation (hP : U * Uᵀ = simplexProjector E) (p q : openSimplex E) :
    ∫ y, innovation U S p q y ∂(vecLaw (p : EuclideanSpace ℝ E)) = 0 := by
  exact ExternalLimit.integral_innovation S hP p q

omit [DecidableEq E] in
 
theorem stronglyMeasurable_prefix {F : Type*} [TopologicalSpace F] (k : ℕ) (f : (Fin k → E) → F) :
    StronglyMeasurable[prefixFiltration E k] fun ω : ℕ → E => f (samplePrefix k ω) :=
  (StronglyMeasurable.of_discrete (f := f)).comp_measurable (comap_measurable (samplePrefix k))

omit [DecidableEq E] in
 
theorem stronglyMeasurable_prefix_next {F : Type*} [TopologicalSpace F] (k : ℕ)
    (f : (Fin k → E) → E → F) :
    StronglyMeasurable[prefixFiltration E (k + 1)]
      fun ω : ℕ → E => f (samplePrefix k ω) (ω k) := by
  have h : StronglyMeasurable fun z : (Fin k → E) × E => f z.1 z.2 := .of_discrete
  exact h.comp_measurable (measurable_prefix_next k.lt_succ_self)

variable (ha : 0 < a) (q₀ p : openSimplex E)

 
noncomputable def tangentScheme (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) :
    Scheme (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) (prefixFiltration E)
      (EuclideanSpace ℝ m) a where
  state n ω := tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)
  drift n ω := toEuclideanCLM (n := m) (𝕜 := ℝ)
    (tangentGain (S.kernel (S.state ha q₀ n (samplePrefix n ω))) U)
  noise n ω := innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n)
  startBound := 2
  driftBound := √(Fintype.card E)
  noiseBound := 2
  adapted_start := stronglyMeasurable_prefix 0 fun x =>
    tangentCoord U ((S.state ha q₀ 0 x : EuclideanSpace ℝ E) - p)
  adapted_drift k := stronglyMeasurable_prefix k fun x => toEuclideanCLM (n := m) (𝕜 := ℝ)
    (tangentGain (S.kernel (S.state ha q₀ k x)) U)
  adapted_noise k := stronglyMeasurable_prefix_next k fun x y =>
    innovation U S p (S.state ha q₀ k x) y
  norm_start_le ω := by
    rw [norm_tangentCoord hP (sum_sub_openSimplex _ p)]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_openSimplex_le_one p,
      norm_openSimplex_le_one (S.state ha q₀ 0 (samplePrefix 0 ω))]
  norm_drift_le k ω := by
    have := nonempty_of_openSimplex p
    exact norm_toEuclideanCLM_tangentGain_le (S.rowStochastic _) hU hP
  norm_noise_le k ω := norm_innovation_le S hP p _ _
  centred k := ExternalLimit.condExp_samplingInnovation S ha q₀ p hP k
  step k ω := tangent_recursion S ha q₀ p hU hP k ω



noncomputable def tangentNoiseCovariance (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    (tangentScheme S ha q₀ p hU hP).NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) where
  cov k ω := toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentContinuationCovariance
    (p : EuclideanSpace ℝ E) (S.kernel (S.state ha q₀ k (samplePrefix k ω))) U)
  covBound := √(Fintype.card E) *
    ‖toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentCovariance (p : EuclideanSpace ℝ E) U)‖ *
      √(Fintype.card E)
  adapted_cov k := stronglyMeasurable_prefix k fun x => toEuclideanCLM (n := m) (𝕜 := ℝ)
    (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel (S.state ha q₀ k x)) U)
  norm_cov_le k ω := by
    have := nonempty_of_openSimplex p
    have h := norm_toEuclideanCLM_tangentGain_le (S.rowStochastic
      (S.state ha q₀ k (samplePrefix k ω))) hU hP
    rw [tangentContinuationCovariance, map_mul, map_mul, toEuclideanCLM_transpose]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) ?_ (norm_nonneg _) (by positivity))
    rwa [norm_star_eq]
  moment k w := by
    have := nonempty_of_openSimplex p
    have h := condExp_prefix_next (vecLaw (p : EuclideanSpace ℝ E)) (n := k)
      (g := fun x y => ⟪w, innovation U S p (S.state ha q₀ k x) y⟫ ^ 2)
      StronglyMeasurable.of_discrete (C := (‖w‖ * 2) ^ 2) fun x y => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_innovation_le S hP p _ y) (norm_nonneg _))) 2
    filter_upwards [h] with ω hω
    rw [tangentContinuationCovariance_eq p _ hP, inner_toEuclideanCLM,
      ← integral_inner_innovation_sq S p hU hP]
    exact hω
  tendsto_cov := by
    filter_upwards [ae_tendsto_innovationCovariance S ha q₀ p hP hcont hq] with ω hω
    simp only [← tangentContinuationCovariance_eq p _ hP] at hω
    have h1 : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
      (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact (h1.tendsto _).comp hω






theorem tendstoInDistribution_sampling (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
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
  refine Scheme.tendstoInDistribution_state (tangentNoiseCovariance S ha q₀ p hU hP hcont hq) ha.le
    hA ?_ hV ?_
  · filter_upwards [ae_tendsto_tangentGain S ha q₀ p hcont hq (U := U)] with ω hω
    have h1 : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
      (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact (h1.tendsto _).comp hω
  · have h := (tangentCovariance_posDef_openSimplex p hU hP).posSemidef.mul_mul_conjTranspose_same
      (tangentGain (S.kernel p) U)
    rwa [conjTranspose_eq_transpose_of_trivial] at h

end CovarianceLoss.LocalizedSampling
