import CovarianceLoss.ContinuationLimit.ConditionalLimit
import CovarianceLoss.GaussianInterval.VarianceCeiling
import CovarianceLoss.ZeroLossLaw













namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.CovarianceOrder
open CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section General

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ}

theorem smoothedVariance_const_mul (c : ℝ) (n : ℕ) (x : Fin n → E) :
    smoothedVariance R (fun y => c * f y) n x = c ^ 2 * smoothedVariance R f n x := by
  unfold smoothedVariance
  simp only [integral_const_mul]
  exact variance_const_mul c _ _

variable [StandardBorelSpace E] [Nonempty E]

theorem centredErrorLaw_terminalLaw (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    centredErrorLaw (R.terminalLaw f) n x = (R.scaledFeatureLaw f n x : Measure ℝ) := by
  rw [errorLaw_self R hf.stronglyMeasurable, centredErrorLaw, R.integral_terminalLaw ha hf hB,
    R.terminalLaw_eq_terminalFeature ha hf hB, Measure.map_map (by fun_prop)
      (R.stronglyMeasurable_terminalFeature hf.stronglyMeasurable n x).measurable]
  rfl

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {Ψ : E → G}
  {C : ℝ} {ψ : G} {v : ℝ}

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace G] in
theorem SettlesAt.inner_real {R : HarmonicRule E a} (h : SettlesAt R f Ψ ψ v) (t : ℝ) :
    SettlesAt R (fun y => ⟪t, f y⟫) Ψ ψ (t ^ 2 * v) := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := h (ε / (t ^ 2 + 1)) (by positivity)
  refine ⟨δ, hδ, N, fun n hn x hx => ?_⟩
  have h1 : (fun y => ⟪t, f y⟫) = fun y => t * f y := by
    funext y
    simp [mul_comm]
  rw [h1, smoothedVariance_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)]
  calc t ^ 2 * |smoothedVariance R f n x - v| ≤ t ^ 2 * (ε / (t ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left (hN n hn x hx) (sq_nonneg t)
    _ ≤ (t ^ 2 + 1) * (ε / (t ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

theorem charFun_gaussianReal_toNNReal (hv : 0 ≤ v) (t : ℝ) :
    charFun (gaussianReal 0 v.toNNReal) t = (Real.exp (-(t ^ 2 * v / 2)) : ℂ) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal v hv]
  push_cast
  congr 1
  ring





theorem exists_wassersteinTwo_centredErrorLaw_le (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hΨ : StronglyMeasurable Ψ) (hC : ∀ y, ‖Ψ y‖ ≤ C) (hv : 0 ≤ v)
    (h : SettlesAt R f Ψ ψ v) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E, ‖∫ z, Ψ z ∂R.opinion n x - ψ‖ ≤ δ →
      wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x) (gaussianReal 0 v.toNNReal) ≤ ε := by
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_scaledFeatureLaw_le R ha hf.stronglyMeasurable
    (B := B) hB hΨ hC (charFun_gaussianReal_toNNReal hv) h.inner_real hε
  refine ⟨δ, hδ, N, fun n hn x hx => ?_⟩
  rw [centredErrorLaw_terminalLaw R ha hf hB]
  exact hN n hn x hx

 
theorem tendsto_wassersteinTwo_centredErrorLaw (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hΨ : StronglyMeasurable Ψ) (hC : ∀ y, ‖Ψ y‖ ≤ C) (hv : 0 ≤ v)
    (h : SettlesAt R f Ψ ψ v) {ω : ℕ → E}
    (hω : Tendsto (fun n => ∫ z, Ψ z ∂R.opinion n (samplePrefix n ω)) atTop (𝓝 ψ)) :
    Tendsto (fun n => wassersteinTwo (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω))
      (gaussianReal 0 v.toNNReal)) atTop (𝓝 0) := by
  simp only [centredErrorLaw_terminalLaw R ha hf hB]
  exact tendsto_wassersteinTwo_scaledFeatureLaw R ha hf.stronglyMeasurable (B := B) hB hΨ hC
    (charFun_gaussianReal_toNNReal hv) h.inner_real hω

end General

section Simplex

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) {a : ℝ} {p : openSimplex E}

 
noncomputable def contrastVar (S : PersistentSmoother E) (p : openSimplex E) (f : E → ℝ) : ℝ :=
  Var[S.kernel p *ᵥ f; vecLaw (p : EuclideanSpace ℝ E)]

omit [MeasurableSingletonClass E] in
theorem contrastVar_nonneg (f : E → ℝ) : 0 ≤ contrastVar S p f :=
  variance_nonneg _ _

 
theorem contrastVar_eq_quadratic (f : E → ℝ) :
    contrastVar S p f = f ⬝ᵥ ((S.kernel p)ᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) *
      S.kernel p) *ᵥ f := by
  rw [contrastVar, variance_vecLaw_eq_quadratic, star_trivial, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec f, vecMul_transpose]

 
theorem contrastVar_eq_tangent {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix E ι ℝ}
    (hP : U * Uᵀ = simplexProjector E) (f : E → ℝ) :
    contrastVar S p f = (Uᵀ *ᵥ f) ⬝ᵥ
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U *ᵥ (Uᵀ *ᵥ f)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card E : ℝ)⁻¹ * ∑ y, f y := ⟨_, rfl⟩
  have h1 : U *ᵥ (Uᵀ *ᵥ f) = fun y => f y - c := by
    funext y
    rw [mulVec_mulVec, hP, simplexProjector, sub_mulVec, one_mulVec, smul_mulVec,
      vecMulVec_mulVec, hc]
    simp [simplexOnes, dotProduct]
  have h2 : S.kernel p *ᵥ (fun y => f y - c) = fun y => (S.kernel p *ᵥ f) y - c := by
    funext y
    simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_row_of_mem_rowStochastic (S.rowStochastic p) y, one_mul]
  have h3 := variance_vecLaw_eq_quadratic p fun y => (S.kernel p *ᵥ f) y - c
  rw [star_trivial] at h3
  rw [← continuationCov_eq_tangent (S.kernel p) p.2.2 hP, dotProduct_continuationCov, h1, h2, ← h3]
  exact (variance_sub_const (measurable_of_countable _).aestronglyMeasurable c).symm

 
theorem settlesAt_contrast (ha : 0 < a) (q₀ : openSimplex E) (hcont : ContinuousAt S.kernel p)
    (f : E → ℝ) :
    SettlesAt (S.rule ha q₀) f (fun y => EuclideanSpace.single y (1 : ℝ)) (p : EuclideanSpace ℝ E)
      (contrastVar S p f) := by
  intro ε hε
  obtain ⟨W, hW⟩ : ∃ W : Matrix E Unit ℝ, W = Matrix.of fun y _ => f y := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : EuclideanSpace ℝ Unit, t = WithLp.toLp 2 fun _ => 1 := ⟨_, rfl⟩
  have h1 : W *ᵥ t.ofLp = f := by
    funext y
    simp [hW, ht, mulVec, dotProduct]
  have h2 : (fun y => ⟪t, coordFeature W y⟫) = f := by
    funext y
    rw [inner_coordFeature, h1]
  have h3 : t.ofLp ⬝ᵥ (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp) =
      contrastVar S p f := by
    rw [dotProduct_continuationCov, h1, contrastVar, variance_vecLaw_eq_quadratic, star_trivial]
  obtain ⟨δ, hδ, h⟩ := exists_smoothedVariance_sub_le S hcont W t hε
  rw [h2, h3] at h
  exact ⟨δ, hδ, 0, fun n _ x hx => h a ha q₀ n x hx⟩

variable [Nonempty E]




theorem exists_wassersteinTwo_contrast_le (ha : 0 < a) (q₀ : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (f : E → ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E,
      ‖(S.state ha q₀ n x : EuclideanSpace ℝ E) - p‖ ≤ δ →
        wassersteinTwo (centredErrorLaw ((S.rule ha q₀).terminalLaw f) n x)
          (gaussianReal 0 (contrastVar S p f).toNNReal) ≤ ε := by
  have hB (y : E) : |f y| ≤ ∑ z, |f z| :=
    Finset.single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_centredErrorLaw_le (S.rule ha q₀) ha
    (measurable_of_countable f) hB (Ψ := fun y => EuclideanSpace.single y (1 : ℝ))
    StronglyMeasurable.of_discrete (C := 1) (fun y => by simp) (contrastVar_nonneg S f)
    (settlesAt_contrast S ha q₀ hcont f) hε
  refine ⟨δ, hδ, N, fun n hn x hx => hN n hn x ?_⟩
  rwa [show ∫ z, EuclideanSpace.single z (1 : ℝ) ∂(S.rule ha q₀).opinion n x =
    (S.state ha q₀ n x : EuclideanSpace ℝ E) from integral_single_vecLaw _]



theorem tendsto_wassersteinTwo_contrast (ha : 0 < a) (q₀ : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (f : E → ℝ) {ω : ℕ → E}
    (hω : Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop
      (𝓝 p)) :
    Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((S.rule ha q₀).terminalLaw f) n (samplePrefix n ω))
      (gaussianReal 0 (contrastVar S p f).toNNReal)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_contrast_le S ha q₀ hcont f hε
  obtain ⟨N', hN'⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hω δ hδ)
  refine ⟨max N N', fun n hn => hN n ((le_max_left _ _).trans hn) _ ?_⟩
  rw [← dist_eq_norm]
  exact (hN' n ((le_max_right _ _).trans hn)).le

end Simplex

end CovarianceLoss.ContinuationLimit
