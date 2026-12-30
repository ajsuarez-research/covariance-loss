import CovarianceLoss.SpectralCollapse.WindowCollapse
import CovarianceLoss.ExternalLimit.MatrixLimit

























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder
open scoped Topology RealInnerProductSpace NNReal

universe u

section LocalGain

variable {E : Type u} [MeasurableSpace E] {P : Measure E} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

 
theorem tendsto_gainAt_of_hasLocalGain {R : GainRecursion P H} {A : H →L[ℝ] H}
    (hloc : R.HasLocalGain A) {ω : ℕ → E} (h : Tendsto (fun n => R.path n ω) atTop (𝓝 0)) :
    Tendsto (fun n => R.gainAt n ω) atTop (𝓝 A) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, N, hN⟩ := hloc (ε / 2) (by positivity)
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 h ρ hρ
  refine ⟨max N N', fun n hn => ?_⟩
  have h1 := hN' n ((le_max_right _ _).trans hn)
  rw [dist_zero_right] at h1
  rw [dist_eq_norm]
  exact (hN n ((le_max_left _ _).trans hn) _ h1.le).trans_lt (by linarith)

end LocalGain

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {a : ℝ} {U : Matrix E m ℝ}

section Displays

variable (S : PersistentSmoother E)



theorem external_meanField (q p : openSimplex E) :
    (S.kernel q)ᵀ *ᵥ (p : EuclideanSpace ℝ E).ofLp - (q : EuclideanSpace ℝ E).ofLp =
      -((S.kernel q)ᵀ *ᵥ ((q : EuclideanSpace ℝ E).ofLp - (p : EuclideanSpace ℝ E).ofLp)) := by
  rw [mulVec_sub, S.invariant q, neg_sub]

 
theorem tangentContinuationCovariance_eq (p : openSimplex E) (K : Matrix E E ℝ)
    (hP : U * Uᵀ = simplexProjector E) :
    tangentContinuationCovariance (p : EuclideanSpace ℝ E) K U =
      Uᵀ * Kᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) * K * U := by
  have hf := covariance_factorization_of_projector (p := (p : EuclideanSpace ℝ E)) p.2.2 hP
  unfold tangentContinuationCovariance tangentGain tangentCovariance
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]
  conv_rhs => rw [hf]
  simp only [Matrix.mul_assoc]

variable [MeasurableSpace E] [MeasurableSingletonClass E]



theorem integral_row_sub (q p : openSimplex E) :
    ∫ y, (S.row q y - (q : EuclideanSpace ℝ E)) ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ (p : EuclideanSpace ℝ E).ofLp -
        (q : EuclideanSpace ℝ E).ofLp) := by
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j => (p.2.1 j).le]
  ext i
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, p.2.2, one_smul]
  simp [Finset.sum_apply, PersistentSmoother.row_apply, mulVec, dotProduct, mul_comm]

end Displays

variable [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)



noncomputable def innovation (U : Matrix E m ℝ) (S : PersistentSmoother E) (p q : openSimplex E)
    (y : E) : EuclideanSpace ℝ m :=
  tangentCoord U (WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ
    (EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E)).ofLp))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem toEuclideanCLM_tangentGain_noise (hP : U * Uᵀ = simplexProjector E) (q : openSimplex E)
    (y : E) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel q) U)
      (tangentCoord U (EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E))) =
        innovation U S p q y :=
  toEuclideanCLM_tangentGain_tangentCoord hP (sum_single_sub_openSimplex y p)





theorem tangent_recursion (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) (n : ℕ)
    (ω : ℕ → E) :
    tangentCoord U ((S.state ha q₀ (n + 1) (samplePrefix (n + 1) ω) : EuclideanSpace ℝ E) - p) =
      (1 - (a + n + 1)⁻¹ • toEuclideanCLM (n := m) (𝕜 := ℝ)
        (tangentGain (S.kernel (S.state ha q₀ n (samplePrefix n ω))) U))
          (tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)) +
        (a + n + 1)⁻¹ • innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n) := by
  have hc : ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) / (a + n + 1)) = (a + n + 1)⁻¹ := by
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    field_simp
  have h := (tangentRecursion S ha q₀ p hU hP).path_succ n ω
  rw [← toEuclideanCLM_tangentGain_noise S p hP]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ =
      tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentGain (S.kernel (S.state ha q₀ n (samplePrefix n ω))) U) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ =
      tangentCoord U (EuclideanSpace.single (ω n) (1 : ℝ) - (p : EuclideanSpace ℝ E)) := ⟨_, rfl⟩
  have h' : tangentCoord U
      ((S.state ha q₀ (n + 1) (samplePrefix (n + 1) ω) : EuclideanSpace ℝ E) - p) =
        θ + ((n : ℝ) + 1)⁻¹ • ((((n : ℝ) + 1) / (a + n + 1)) • T (ζ - θ)) := by
    have hg : (tangentRecursion S ha q₀ p hU hP).gainAt n ω =
        (((n : ℝ) + 1) / (a + n + 1)) • T := by
      rw [hT]
      change toEuclideanCLM (n := m) (𝕜 := ℝ) (_ • _) = _
      rw [map_smul]
    rw [hθ, hζ]
    refine h.trans ?_
    rw [hg]
    rfl
  rw [h', ← hθ, ← hT, ← hζ]
  change _ = (θ - (a + n + 1)⁻¹ • T θ) + (a + n + 1)⁻¹ • T ζ
  rw [smul_smul, hc, map_sub T ζ θ]
  module




theorem integral_inner_innovation_sq (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (q : openSimplex E) (t : EuclideanSpace ℝ m) :
    ∫ y, ⟪t, innovation U S p q y⟫ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      t.ofLp ⬝ᵥ ((Uᵀ * (S.kernel q)ᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) *
        S.kernel q * U) *ᵥ t.ofLp) := by
  have h := integral_inner_noise_sq S one_pos p p hU hP (tangentGain (S.kernel q) U) t
  rw [← tangentContinuationCovariance_eq p (S.kernel q) hP, tangentContinuationCovariance, ← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← toEuclideanCLM_tangentGain_noise S p hP]
  rfl

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem tendsto_kernel_state (hcont : ContinuousAt S.kernel p) {q : ℕ → openSimplex E}
    (hq : Tendsto (fun n => (q n : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    Tendsto (fun n => S.kernel (q n)) atTop (𝓝 (S.kernel p)) :=
  hcont.tendsto.comp (tendsto_subtype_rng.2 hq)

omit [MeasurableSingletonClass E] in
 
theorem ae_tendsto_tangentGain (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => tangentGain (S.kernel (S.state ha q₀ n (samplePrefix n ω))) U) atTop
        (𝓝 (tangentGain (S.kernel p) U)) := by
  filter_upwards [hq] with ω hω
  have h1 : Continuous fun M : Matrix E E ℝ => tangentGain M U := by
    unfold tangentGain
    fun_prop
  exact (h1.tendsto _).comp (tendsto_kernel_state S p hcont hω)

omit [MeasurableSingletonClass E] in



theorem ae_tendsto_innovationCovariance (hP : U * Uᵀ = simplexProjector E)
    (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => Uᵀ * (S.kernel (S.state ha q₀ n (samplePrefix n ω)))ᵀ *
        probabilityCovariance (p : EuclideanSpace ℝ E) *
          S.kernel (S.state ha q₀ n (samplePrefix n ω)) * U) atTop
        (𝓝 (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) := by
  filter_upwards [hq] with ω hω
  rw [tangentContinuationCovariance_eq p (S.kernel p) hP]
  have h1 : Continuous fun M : Matrix E E ℝ =>
      Uᵀ * Mᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) * M * U := by
    fun_prop
  exact (h1.tendsto _).comp (tendsto_kernel_state S p hcont hω)

 
theorem ae_tendsto_gainAt (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (tangentRecursion S ha q₀ p hU hP).gainAt n ω) atTop
        (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U))) := by
  filter_upwards [hq] with ω hω
  refine tendsto_gainAt_of_hasLocalGain (hasLocalGain_tangentRecursion S ha q₀ p hU hP hcont) ?_
  have h1 : Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)
      atTop (𝓝 0) := by
    have h := hω.sub_const (p : EuclideanSpace ℝ E)
    rwa [sub_self] at h
  have h2 := ((tangentCoord U).continuous.tendsto 0).comp h1
  rw [map_zero] at h2
  exact h2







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
      (multivariateGaussian 0 V) :=
  tendstoInDistribution_sqrt_smul_path (tangentRecursion S ha q₀ p hU hP) hA
    (ae_tendsto_gainAt S ha q₀ p hU hP hcont hq)
    (fun w => by
      have h := integral_inner_noise_sq S ha q₀ p hU hP 1 w
      simpa using h)
    (tangentCovariance_posDef_openSimplex p hU hP).posSemidef hV

 
noncomputable def tangentLift (U : Matrix E m ℝ) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ E :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin U)

omit [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem ofLp_tangentLift (z : EuclideanSpace ℝ m) : (tangentLift U z).ofLp = U *ᵥ z.ofLp :=
  rfl

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem tangentLift_tangentCoord (hP : U * Uᵀ = simplexProjector E) {v : EuclideanSpace ℝ E}
    (hv : ∑ i, v i = 0) : tangentLift U (tangentCoord U v) = v := by
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_tangentLift, ofLp_tangentCoord, mulVec_transpose_mulVec hP hv]





theorem tendstoInDistribution_sampling_simplex (hcont : ContinuousAt S.kernel p)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    {V : Matrix m m ℝ}
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
        √n • ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) -
          (p : EuclideanSpace ℝ E)))
      atTop (tangentLift U)
      (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V) := by
  have h := (tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA hV hq).continuous_comp
    (tangentLift U).continuous
  have e : (fun (n : ℕ) (ω : ℕ → E) =>
      √n • ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) -
        (p : EuclideanSpace ℝ E))) =
      fun (n : ℕ) => tangentLift U ∘ fun ω => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)) := by
    funext n ω
    rw [Function.comp_apply, map_smul, tangentLift_tangentCoord hP (sum_sub_openSimplex _ p)]
  rw [e]
  exact h

end CovarianceLoss.ExternalLimit
