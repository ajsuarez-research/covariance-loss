import CovarianceLoss.PersistentCoverage.RefreshFamily
import CovarianceLoss.PersistentCoverage.TangentEigenvalues



















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open CovarianceLoss.ExternalLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProduct Ring

universe u

section Symmetric

variable {E : Type u} [Fintype E]

theorem isSymmetric_mul_mul {R C : tangentSpace E →L[ℝ] tangentSpace E} (hR : R.IsPositive)
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) :
    ((R * C * R : tangentSpace E →L[ℝ] tangentSpace E) :
      tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric := by
  intro v w
  change ⟪R (C (R v)), w⟫ = ⟪v, R (C (R w))⟫
  have h1 := hR.isSymmetric
  exact ((h1 _ _).trans (hC _ _)).trans (h1 _ _)

variable [DecidableEq E] (S : PersistentSmoother E) (p : openSimplex E)

 
theorem isPositive_continuationOp : (continuationOp S p).IsPositive := by
  have : Nonempty E := nonempty_of_openSimplex p
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  rw [← coordOp_continuation S p hU hP, isPositive_coordOp_iff]
  have h1 := (tangentCovariance_posDef_openSimplex p hU hP).posSemidef.mul_mul_conjTranspose_same
    (tangentGain (S.kernel p) U)
  rwa [conjTranspose_eq_transpose_of_trivial] at h1

variable [Nontrivial E] (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)

include hA

 
theorem isPosDef_continuationOp : IsPosDef (continuationOp S p) :=
  ⟨isPositive_continuationOp S p, fun _ hv => inner_continuationOp_pos S p hA hv⟩

variable {V : tangentSpace E →L[ℝ] tangentSpace E}
  (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
    continuationOp S p)

include hV

 
theorem isPosDef_solution : IsPosDef V := by
  refine ⟨?_, fun _ hv => inner_solution_pos S p hA hV hv⟩
  have h1 := covariance_order_tangent S p hA hV
  exact ContinuousLinearMap.nonneg_iff_isPositive.1 ((ContinuousLinearMap.nonneg_iff_isPositive.2
    (isPositive_continuationOp S p)).trans (h1.1.trans h1.2.1))

end Symmetric

section Plugin

theorem tendsto_eNorm_starAlgEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : Type*} [Fintype m] [DecidableEq m]
    (Ψ : Matrix m m ℝ ≃⋆ₐ[ℝ] (H →L[ℝ] H)) {M : ℕ → Matrix m m ℝ} {G : Matrix m m ℝ}
    (h : Tendsto M atTop (𝓝 G)) : Tendsto (fun n => ‖Ψ (M n) - Ψ G‖ₑ) atTop (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1
    (((continuous_starAlgEquiv Ψ).tendsto _).comp h))
  rw [ENNReal.ofReal_zero] at h1
  exact h1.congr fun n => ofReal_norm _

theorem sum_probabilityCovariance_mulVec {E : Type u} [Fintype E] [DecidableEq E] {q : E → ℝ}
    (hq : ∑ i, q i = 1) (v : E → ℝ) : ∑ i, (probabilityCovariance q *ᵥ v) i = 0 := by
  have h1 : simplexOnes E ⬝ᵥ (probabilityCovariance q *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ones_vecMul_probabilityCovariance hq, zero_dotProduct]
  simpa [simplexOnes, dotProduct] using h1

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E) {p : openSimplex E}
  {a : ℝ} (ha : 0 < a) (q₀ : openSimplex E)

 
noncomputable def pluginOp (n : ℕ) (x : Fin n → E) : tangentSpace E →L[ℝ] tangentSpace E :=
  tangentOp ((S.kernel (S.state ha q₀ n x))ᵀ *
    probabilityCovariance (S.state ha q₀ n x : EuclideanSpace ℝ E) *
      S.kernel (S.state ha q₀ n x)) + (n : ℝ)⁻¹ • 1

 
theorem coe_pluginOp (n : ℕ) (x : Fin n → E) (v : tangentSpace E) :
    (pluginOp S ha q₀ n x v : EuclideanSpace ℝ E) =
      toEuclideanCLM (n := E) (𝕜 := ℝ) ((S.kernel (S.state ha q₀ n x))ᵀ *
        probabilityCovariance (S.state ha q₀ n x : EuclideanSpace ℝ E) *
          S.kernel (S.state ha q₀ n x)) v + (n : ℝ)⁻¹ • (v : EuclideanSpace ℝ E) := by
  rw [pluginOp, _root_.add_apply, Submodule.coe_add, coe_tangentOp_of_mem]
  · rfl
  · change ∑ i, (((S.kernel (S.state ha q₀ n x))ᵀ *
        probabilityCovariance (S.state ha q₀ n x : EuclideanSpace ℝ E) *
          S.kernel (S.state ha q₀ n x)) *ᵥ (v : EuclideanSpace ℝ E).ofLp) i = 0
    rw [Matrix.mul_assoc, ← mulVec_mulVec,
      sum_transpose_mulVec_real (S.rowStochastic _), ← mulVec_mulVec]
    exact sum_probabilityCovariance_mulVec (S.state ha q₀ n x).2.2 _

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty E] {U : Matrix E m ℝ}
  (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

theorem coordOp_pluginShape (n : ℕ) (x : Fin n → E) :
    coordOp hU hP (pluginShape S ha q₀ U n x) = pluginOp S ha q₀ n x := by
  rw [pluginShape, pluginOp, map_add, map_smul, map_one, ← coordOp_compress hU hP, continuationCov]
  simp only [Matrix.mul_assoc]

omit hU hP in
theorem isPosDef_pluginOp {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    IsPosDef (pluginOp S ha q₀ n x) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  rw [← coordOp_pluginShape S ha q₀ hU hP, isPosDef_coordOp_iff]
  exact posDef_pluginShape S ha q₀ U hn x

 
theorem ae_tendsto_pluginOp [MeasurableSpace E] [MeasurableSingletonClass E]
    (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => ‖pluginOp S ha q₀ n (samplePrefix n ω) - continuationOp S p‖ₑ) atTop
        (𝓝 0) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  filter_upwards [hq] with ω hω
  refine (tendsto_eNorm_starAlgEquiv (coordOp hU hP)
    (tendsto_pluginShape S ha q₀ hcont hP hω)).congr fun n => ?_
  rw [coordOp_pluginShape, coordOp_continuation]

 
theorem vanishes_pluginOp [MeasurableSpace E] [MeasurableSingletonClass E]
    (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E))
      fun n x => ‖pluginOp S ha q₀ n x - continuationOp S p‖ₑ :=
  vanishesInProbability_of_ae_prefix (fun _ => measurable_of_countable _)
    (ae_tendsto_pluginOp S ha q₀ hcont hq)

end Plugin

section Coverage

variable {E : Type u} [Fintype E] [DecidableEq E] [Nontrivial E] (S : PersistentSmoother E)
  {p : openSimplex E}

 
noncomputable def ballQuantile (p : openSimplex E) (α : ℝ) : ℝ :=
  lawQuantile (weightedChiSq (tangentEigenvalues (isPositive_continuationOp S p).isSymmetric)) (1 - α)

 
noncomputable def chiSqQuantile (E : Type u) [Fintype E] (α : ℝ) : ℝ :=
  lawQuantile (weightedChiSq fun _ : Fin (Fintype.card E - 1) => 1) (1 - α)

variable [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (ha : 0 < a) (q₀ : openSimplex E)
  (hcont : ContinuousAt S.kernel p)
  (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
  (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
    Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
  {V : tangentSpace E →L[ℝ] tangentSpace E}
  (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
    continuationOp S p)

include hcont hA hq hV



theorem scalar_coverage_tangent {f : E → ℝ} (hf : ∃ i j, f i ≠ f j) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ((contrastVariance V f = contrastVariance (continuationOp S p) f ↔ S.kernel p *ᵥ f = f) ∧
      (contrastVariance V f = ∑ i, (p : EuclideanSpace ℝ E) i *
          (f i - ∑ j, (p : EuclideanSpace ℝ E) j * f j) ^ 2 ↔ S.kernel p *ᵥ f = f)) ∧
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        ((S.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (contrastVariance (continuationOp S p) f / contrastVariance V f))) ∧
    limitCoverage α (contrastVariance (continuationOp S p) f / contrastVariance V f) ≤ 1 - α ∧
    (limitCoverage α (contrastVariance (continuationOp S p) f / contrastVariance V f) = 1 - α ↔
      S.kernel p *ᵥ f = f) ∧
    ((S.kernel p).IsIrreducible →
      limitCoverage α (contrastVariance (continuationOp S p) f / contrastVariance V f) < 1 - α) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hV' := coordinates_of_solution S p hU hP hV
  have hVeq : coordOp hU hP ((coordOp hU hP).symm V) = V := StarAlgEquiv.apply_symm_apply _ V
  have h := persistent_scalar_coverage S ha q₀ hcont hU hP (spectrum_of_eigenvalue S p hU hP hA)
    hV' hq hf hα
  simp only [← contrastVariance_coordOp hU hP, hVeq, coordOp_continuation S p hU hP] at h
  exact h



theorem ball_coverage_tangent {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
        (fun n x => n * (S.rule ha q₀).credibleRadius (coordinate E) α n x ^ 2)
        (ballQuantile S p α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈
          (S.rule ha q₀).credibleBall (coordinate E) α n (samplePrefix n ω)}) atTop
        (𝓝 ((weightedChiSq (tangentEigenvalues (isPosDef_solution S p hA hV).1.isSymmetric)).real
          (Set.Iic (ballQuantile S p α)))) ∧
      (weightedChiSq (tangentEigenvalues (isPosDef_solution S p hA hV).1.isSymmetric)).real
        (Set.Iic (ballQuantile S p α)) ≤ 1 - α ∧
      ((weightedChiSq (tangentEigenvalues (isPosDef_solution S p hA hV).1.isSymmetric)).real
        (Set.Iic (ballQuantile S p α)) < 1 - α ↔ S.kernel p ≠ 1) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hV' := coordinates_of_solution S p hU hP hV
  have hVeq : coordOp hU hP ((coordOp hU hP).symm V) = V := StarAlgEquiv.apply_symm_apply _ V
  obtain ⟨hG, hH, h⟩ := persistent_ball_coverage S ha q₀ hcont hU hP
    (spectrum_of_eigenvalue S p hU hP hA) hV' hq hα
  rw [weightedChiSq_tangentEigenvalues hU hP hG (coordOp_continuation S p hU hP)
      (isPositive_continuationOp S p).isSymmetric,
    weightedChiSq_tangentEigenvalues hU hP hH hVeq
      (isPosDef_solution S p hA hV).1.isSymmetric] at h
  exact h





theorem ellipsoid_coverage_tangent
    {G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E}
    (hpd : ∀ n, 0 < n → ∀ x, IsPosDef (G n x))
    (hG : VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E))
      fun n x => ‖G n x - continuationOp S p‖ₑ)
    {R : tangentSpace E →L[ℝ] tangentSpace E} (hR : R.IsPositive)
    (hRG : R * R * continuationOp S p = 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E)) (tangentQuantile (S.rule ha q₀) G α)
        (chiSqQuantile E α) ∧
      (∀ n x, 1 - α ≤ (continuation ((S.rule ha q₀).future n) x).real
        {y | terminalVec (S.rule ha q₀) n x y ∈ tangentEllipsoid (S.rule ha q₀) G α n x}) ∧
      ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
        (fun n x => (continuation ((S.rule ha q₀).future n) x).real
          {y | terminalVec (S.rule ha q₀) n x y ∈ tangentEllipsoid (S.rule ha q₀) G α n x})
        (1 - α) ∧
      (∀ j, 1 ≤ tangentEigenvalues
        (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric) j) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈
          tangentEllipsoid (S.rule ha q₀) G α n (samplePrefix n ω)}) atTop
        (𝓝 ((weightedChiSq (tangentEigenvalues
          (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric))).real
            (Set.Iic (chiSqQuantile E α)))) ∧
      (weightedChiSq (tangentEigenvalues
        (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric))).real
          (Set.Iic (chiSqQuantile E α)) ≤ 1 - α ∧
      ((weightedChiSq (tangentEigenvalues
        (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric))).real
          (Set.Iic (chiSqQuantile E α)) < 1 - α ↔ S.kernel p ≠ 1) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hV' := coordinates_of_solution S p hU hP hV
  have hVeq : coordOp hU hP ((coordOp hU hP).symm V) = V := StarAlgEquiv.apply_symm_apply _ V
  have hcov := coordOp_continuation S p hU hP
  have hM (i j : Fin (Fintype.card E - 1)) := convergesInProbability_entry hU hP
    (M := fun n x => (coordOp hU hP).symm (G n x))
    (G := tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (P := vecLaw (p : EuclideanSpace ℝ E))
    (by simpa only [StarAlgEquiv.apply_symm_apply, hcov] using hG) i j
  have hnorm : coordOp hU hP (normalizedCovariance (tangentContinuationCovariance
      (p : EuclideanSpace ℝ E) (S.kernel p) U) ((coordOp hU hP).symm V)) = R * V * R := by
    rw [coordOp_normalizedCovariance hU hP hR (by rw [hcov]; exact hRG), hVeq]
  obtain ⟨h1, h2, h3, hN, h4, h5⟩ := persistent_ellipsoid_coverage S ha q₀ hcont hU hP
    (spectrum_of_eigenvalue S p hU hP hA) hV' hq (fun n hn x => posDef_symm hU hP (hpd n hn x)) hM hα
  rw [weightedChiSq_tangentEigenvalues hU hP hN hnorm
    (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric)] at h5
  simp only [tangentEllipsoid_eq] at h2 h3 h5
  rw [tangentQuantile_eq] at h1
  exact ⟨h1, h2, h3, one_le_tangentEigenvalues hU hP hN hnorm _ h4, h5⟩

 
theorem pluginEllipsoid_coverage_tangent
    {R : tangentSpace E →L[ℝ] tangentSpace E} (hR : R.IsPositive)
    (hRG : R * R * continuationOp S p = 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
        (tangentQuantile (S.rule ha q₀) (pluginOp S ha q₀) α) (chiSqQuantile E α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈
          tangentEllipsoid (S.rule ha q₀) (pluginOp S ha q₀) α n (samplePrefix n ω)}) atTop
        (𝓝 ((weightedChiSq (tangentEigenvalues
          (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric))).real
            (Set.Iic (chiSqQuantile E α)))) :=
  have h := ellipsoid_coverage_tangent S ha q₀ hcont hA hq hV
    (fun _ hn x => isPosDef_pluginOp S ha q₀ hn x) (vanishes_pluginOp S ha q₀ hcont hq) hR hRG hα
  ⟨h.1, h.2.2.2.2.1⟩

end Coverage

section Examples

open CovarianceLoss.GaussianInterval.PersistentSmoother

variable {E : Type u} [Fintype E] [DecidableEq E]



theorem eigenfunction_variances_tangent [Nontrivial E] (S : PersistentSmoother E)
    {p : openSimplex E} (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
    {V : tangentSpace E →L[ℝ] tangentSpace E}
    (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
      continuationOp S p) {f : E → ℝ} (hf : ∃ i j, f i ≠ f j) {β : ℝ}
    (hβ : S.kernel p *ᵥ f = β • f) :
    1 / 2 < β ∧
      contrastVariance (continuationOp S p) f = β ^ 2 * ∑ i, (p : EuclideanSpace ℝ E) i *
        (f i - ∑ j, (p : EuclideanSpace ℝ E) j * f j) ^ 2 ∧
      contrastVariance V f = β ^ 2 / (2 * β - 1) * ∑ i, (p : EuclideanSpace ℝ E) i *
        (f i - ∑ j, (p : EuclideanSpace ℝ E) j * f j) ^ 2 ∧
      contrastVariance (continuationOp S p) f = (2 * β - 1) * contrastVariance V f := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hVeq : coordOp hU hP ((coordOp hU hP).symm V) = V := StarAlgEquiv.apply_symm_apply _ V
  have h := eigenfunction_variances p.2.2 (sum_row_of_mem_rowStochastic (S.rowStochastic p)) hU hP
    (spectrum_of_eigenvalue S p hU hP hA) (coordinates_of_solution S p hU hP hV) hf hβ
  simp only [← contrastVariance_coordOp hU hP, hVeq, coordOp_continuation S p hU hP] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩




theorem refresh_covariances_tangent [Nonempty E] {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc : 1 / 2 < c)
    (p : openSimplex E) (V : tangentSpace E →L[ℝ] tangentSpace E) :
    gainOp (refresh (E := E) c h0 h1) p = c • 1 ∧
      continuationOp (refresh (E := E) c h0 h1) p = c ^ 2 • multinomialOp p ∧
      ((gainOp (refresh (E := E) c h0 h1) p - (2 : ℝ)⁻¹ • 1) * V +
          V * ((gainOp (refresh (E := E) c h0 h1) p)† - (2 : ℝ)⁻¹ • 1) =
            continuationOp (refresh (E := E) c h0 h1) p ↔
        V = (c ^ 2 / (2 * c - 1)) • multinomialOp p) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  obtain ⟨V', rfl⟩ := exists_coordOp hU hP V
  obtain ⟨h2, h3⟩ := refresh_covariances hU hP hc (p : EuclideanSpace ℝ E) V'
  have h4 := coordOp_gain (refresh (E := E) c h0 h1) p hU hP
  have h5 := coordOp_continuation (refresh (E := E) c h0 h1) p hU hP
  refine ⟨?_, ?_, ?_⟩
  · rw [← h4]
    change coordOp hU hP (tangentGain (refreshMatrix c p) U) = _
    rw [tangentGain_refreshMatrix hU hP, map_smul, map_one]
  · rw [← h5, ← coordOp_multinomial p hU hP, ← map_smul]
    exact congrArg _ h2
  · rw [← h4, ← h5, lyapunov_iff, StarAlgEquiv.symm_apply_apply, ← coordOp_multinomial p hU hP,
      ← map_smul]
    exact h3.trans (coordOp hU hP).injective.eq_iff.symm

end Examples

end CovarianceLoss.PersistentCoverage
