import CovarianceLoss.ParametricLimit.Coverage
import CovarianceLoss.ParametricLimit.HarmonicSteps
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate




























namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.MartingaleArray
open CovarianceLoss.GeneralGains
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [MeasurableSpace E]
  {law : Kernel (EuclideanSpace ℝ ι) E} {s : EuclideanSpace ℝ ι × E → EuclideanSpace ℝ ι}
  {Θ : Set (EuclideanSpace ℝ ι)} {A V : Matrix ι ι ℝ} {B C β : ℝ} {b : ℕ → ℝ}
  {t θs : EuclideanSpace ℝ ι}

 
noncomputable def informationMatrix (law : Kernel (EuclideanSpace ℝ ι) E)
    (s : EuclideanSpace ℝ ι × E → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ y, s (θ, y) i * s (θ, y) j ∂(law θ)



structure IsVectorScoreModel (law : Kernel (EuclideanSpace ℝ ι) E)
    (s : EuclideanSpace ℝ ι × E → EuclideanSpace ℝ ι) (Θ : Set (EuclideanSpace ℝ ι)) (B C : ℝ) :
    Prop where
  measurable_score : Measurable s
  measurableSet : MeasurableSet Θ
  mean_zero : ∀ θ ∈ Θ, ∫ y, s (θ, y) ∂(law θ) = 0
  information_posDef : ∀ θ ∈ Θ, (informationMatrix law s θ).PosDef
  continuousWithinAt : ∀ θ ∈ Θ, ContinuousWithinAt (informationMatrix law s) Θ θ
  nonneg_left : 0 ≤ B
  nonneg_right : 0 ≤ C
  fourth_moment : ∀ θ ∈ Θ, ∫⁻ y, ‖toEuclideanCLM (𝕜 := ℝ) (informationMatrix law s θ)⁻¹
    (s (θ, y))‖ₑ ^ 4 ∂(law θ) ≤ ENNReal.ofReal (B + C * ‖θ‖ ^ 4)

omit [DecidableEq ι] in
theorem measurable_informationMatrix [IsSFiniteKernel law] (hs : Measurable s) :
    Measurable (informationMatrix law s) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have h1 : Measurable fun q => s q i * s q j :=
    (((EuclideanSpace.proj i).continuous.measurable.comp hs).mul
      ((EuclideanSpace.proj j).continuous.measurable.comp hs) : Measurable _)
  exact (h1.stronglyMeasurable.integral_kernel_prod_right' (κ := law)).measurable

 
theorem measurable_matrix_inv : Measurable fun M : Matrix ι ι ℝ => M⁻¹ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have h1 : Measurable fun M : Matrix ι ι ℝ => M.det := continuous_id.matrix_det.measurable
  have h2 : Measurable fun M : Matrix ι ι ℝ => M.adjugate i j :=
    (continuous_id.matrix_adjugate.matrix_elem i j).measurable
  have h3 : (fun M : Matrix ι ι ℝ => M⁻¹ i j) = fun M => (M.det)⁻¹ * M.adjugate i j := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [h3]
  exact h1.inv.mul h2

 
theorem measurable_vectorGradient [IsSFiniteKernel law] (hs : Measurable s) (A : Matrix ι ι ℝ) :
    Measurable fun q : EuclideanSpace ℝ ι × E =>
      toEuclideanCLM (𝕜 := ℝ) (A * (informationMatrix law s q.1)⁻¹) (s q) := by
  have h1 : Measurable fun M : Matrix ι ι ℝ => A * M :=
    (continuous_const.matrix_mul continuous_id).measurable
  have h2 : Measurable fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι =>
      toEuclideanCLM (𝕜 := ℝ) p.1 p.2 := by fun_prop
  have h3 : Measurable fun q : EuclideanSpace ℝ ι × E => informationMatrix law s q.1 :=
    (measurable_informationMatrix hs).comp measurable_fst
  have h4 : Measurable fun q : EuclideanSpace ℝ ι × E => A * (informationMatrix law s q.1)⁻¹ :=
    h1.comp (measurable_matrix_inv.comp h3)
  have h5 := h2.comp (h4.prodMk hs)
  simpa only [Function.comp_def] using h5

namespace IsVectorScoreModel

 
theorem memLp_score (h : IsVectorScoreModel law s Θ B C) {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ Θ) :
    MemLp (fun y => s (θ, y)) 2 (law θ) := by
  have hm : Measurable fun y => s (θ, y) := h.measurable_score.comp measurable_prodMk_left
  refine MemLp.of_eval_piLp fun i => ?_
  have h1 : Measurable fun y => s (θ, y) i :=
    (EuclideanSpace.proj i).continuous.measurable.comp hm
  refine (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 ?_
  by_contra h2
  have h3 := (h.information_posDef θ hθ).diag_pos (i := i)
  have h4 : informationMatrix law s θ i i = 0 := by
    change ∫ y, s (θ, y) i * s (θ, y) i ∂(law θ) = 0
    simp only [← sq]
    exact integral_undef h2
  exact h3.ne' h4

 
theorem integral_dotProduct_sq (h : IsVectorScoreModel law s Θ B C) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ Θ) (w : ι → ℝ) :
    ∫ y, (w ⬝ᵥ s (θ, y)) ^ 2 ∂(law θ) = w ⬝ᵥ informationMatrix law s θ *ᵥ w := by
  have h1 (i : ι) : MemLp (fun y => s (θ, y) i) 2 (law θ) := (h.memLp_score hθ).eval_piLp i
  have h2 (i j : ι) : Integrable (fun y => w i * w j * (s (θ, y) i * s (θ, y) j)) (law θ) :=
    ((h1 i).integrable_mul (h1 j)).const_mul _
  have h3 (y : E) : (w ⬝ᵥ s (θ, y)) ^ 2 =
      ∑ i, ∑ j, w i * w j * (s (θ, y) i * s (θ, y) j) := by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h3]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h2 i j, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  change w i * w j * informationMatrix law s θ i j = _
  ring

variable [IsMarkovKernel law]

 
noncomputable def model (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ) :
    GradientModel (EuclideanSpace ℝ ι) E where
  law := law
  isMarkovKernel_law := inferInstance
  gradient q := toEuclideanCLM (𝕜 := ℝ) (A * (informationMatrix law s q.1)⁻¹) (s q)
  measurable_gradient := measurable_vectorGradient h.measurable_score A

theorem isRegular (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ) :
    (h.model A).IsRegular Θ (‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 4 * B)
      (‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 4 * C) where
  measurableSet := h.measurableSet
  nonneg_left := mul_nonneg (by positivity) h.nonneg_left
  nonneg_right := mul_nonneg (by positivity) h.nonneg_right
  mean_zero θ hθ := by
    change ∫ y, toEuclideanCLM (𝕜 := ℝ) (A * (informationMatrix law s θ)⁻¹) (s (θ, y)) ∂(law θ) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ ((h.memLp_score hθ).integrable one_le_two),
      h.mean_zero θ hθ, map_zero]
  fourth_moment θ hθ := by
    have h1 (y : E) : ‖(h.model A).gradient (θ, y)‖ₑ ^ 4 ≤
        ENNReal.ofReal (‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 4) *
          ‖toEuclideanCLM (𝕜 := ℝ) (informationMatrix law s θ)⁻¹ (s (θ, y))‖ₑ ^ 4 := by
      have h2 : (h.model A).gradient (θ, y) = toEuclideanCLM (𝕜 := ℝ) A
          (toEuclideanCLM (𝕜 := ℝ) (informationMatrix law s θ)⁻¹ (s (θ, y))) := by
        change toEuclideanCLM (𝕜 := ℝ) (A * (informationMatrix law s θ)⁻¹) (s (θ, y)) = _
        rw [map_mul]
        rfl
      rw [h2, enorm_pow_eq_ofReal, enorm_pow_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
        ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (ContinuousLinearMap.le_opNorm _ _) 4)
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h.fourth_moment θ hθ) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

 
theorem form_eq (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ Θ) :
    (h.model A).form t θ = t ⬝ᵥ (A * (informationMatrix law s θ)⁻¹ * Aᵀ) *ᵥ t := by
  have hI := h.information_posDef θ hθ
  have hdet : IsUnit (informationMatrix law s θ).det := hI.det_pos.ne'.isUnit
  have hsymm : (informationMatrix law s θ)⁻¹ᵀ = (informationMatrix law s θ)⁻¹ := by
    rw [transpose_nonsing_inv]
    congr 1
    simpa only [conjTranspose_eq_transpose_of_trivial] using hI.isHermitian.eq
  have h1 : (h.model A).form t θ =
      ∫ y, ((t ᵥ* (A * (informationMatrix law s θ)⁻¹)) ⬝ᵥ s (θ, y)) ^ 2 ∂(law θ) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change ⟪t, toEuclideanCLM (𝕜 := ℝ) (A * (informationMatrix law s θ)⁻¹) (s (θ, y))⟫ ^ 2 = _
    rw [inner_toEuclideanCLM, dotProduct_mulVec]
  have h2 : informationMatrix law s θ *ᵥ (t ᵥ* (A * (informationMatrix law s θ)⁻¹)) = Aᵀ *ᵥ t := by
    rw [← mulVec_transpose, transpose_mul, hsymm, mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [h1, h.integral_dotProduct_sq hθ, h2, ← dotProduct_mulVec, mulVec_mulVec]

omit [IsMarkovKernel law] in
theorem posSemidef_covariance (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ)
    (hθ : θs ∈ Θ) : (A * (informationMatrix law s θs)⁻¹ * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (h.information_posDef θs hθ).inv.posSemidef.mul_mul_conjTranspose_same A

theorem continuousWithinAt_form (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ)
    (t : EuclideanSpace ℝ ι) (hθ : θs ∈ Θ) : ContinuousWithinAt ((h.model A).form t) Θ θs := by
  have h1 : ContinuousAt (fun M : Matrix ι ι ℝ => M⁻¹) (informationMatrix law s θs) := by
    refine continuousAt_matrix_inv _ ?_
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (h.information_posDef θs hθ).det_pos.ne'
  have h2 : Continuous fun M : Matrix ι ι ℝ => t ⬝ᵥ (A * M * Aᵀ) *ᵥ t := by fun_prop
  have h3 := h2.continuousAt.comp_continuousWithinAt
    (h1.comp_continuousWithinAt (h.continuousWithinAt θs hθ))
  exact h3.congr (fun _ hx => h.form_eq A t hx) (h.form_eq A t hθ)

 
theorem charFun_limit (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ) (hθ : θs ∈ Θ)
    (t : EuclideanSpace ℝ ι) :
    charFun (multivariateGaussian 0 (A * (informationMatrix law s θs)⁻¹ * Aᵀ)) t =
      (Real.exp (-(1 * (h.model A).form t θs / 2)) : ℂ) := by
  rw [charFun_multivariateGaussian (h.posSemidef_covariance A hθ), h.form_eq A t hθ,
    inner_zero_right]
  push_cast
  congr 1
  ring

variable [StandardBorelSpace E] [Nonempty E]




theorem tendsto_posterior (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ)
    (hst : (h.model A).Stays Θ harmonicStep) (hθ : θs ∈ Θ) {ϑ : ℕ → EuclideanSpace ℝ ι}
    (hϑ : Tendsto ϑ atTop (𝓝 θs)) (hmem : ∀ᶠ n in atTop, ϑ n ∈ Θ) :
    Tendsto (fun n => (h.model A).rescaledPosterior (laterSteps harmonicStep n)
      (tailNorm harmonicStep n)⁻¹ (ϑ n)) atTop
        (𝓝 (multivariateGaussian 0
          (A * (informationMatrix law s θs)⁻¹ * Aᵀ)).toProbabilityMeasure) :=
  (h.isRegular A).tendsto_rescaledPosterior_of_tendsto hst (fun n => (harmonicStep_pos n).le)
    isScale_harmonicStep (fun t => h.continuousWithinAt_form A t hθ)
    (G := (multivariateGaussian 0
      (A * (informationMatrix law s θs)⁻¹ * Aᵀ)).toProbabilityMeasure)
    (fun t => h.charFun_limit A hθ t) (tendsto_nhdsWithin_iff.2 ⟨hϑ, hmem⟩)



theorem ae_tendsto_posterior (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ)
    (hst : (h.model A).Stays Θ harmonicStep) (hθ : θs ∈ Θ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ϑ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hϑ : ∀ᵐ ω ∂P, Tendsto (fun n => ϑ n ω) atTop (𝓝 θs))
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ϑ n ω ∈ Θ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (h.model A).rescaledPosterior (laterSteps harmonicStep n)
      (tailNorm harmonicStep n)⁻¹ (ϑ n ω)) atTop
        (𝓝 (multivariateGaussian 0
          (A * (informationMatrix law s θs)⁻¹ * Aᵀ)).toProbabilityMeasure) := by
  filter_upwards [hϑ, hmem] with ω h1 h2
  exact h.tendsto_posterior A hst hθ h1 h2

 
theorem ae_tendsto_posterior_one (h : IsVectorScoreModel law s Θ B C)
    (hst : (h.model 1).Stays Θ harmonicStep) (hθ : θs ∈ Θ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ϑ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hϑ : ∀ᵐ ω ∂P, Tendsto (fun n => ϑ n ω) atTop (𝓝 θs))
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ϑ n ω ∈ Θ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (h.model 1).rescaledPosterior (laterSteps harmonicStep n)
      (tailNorm harmonicStep n)⁻¹ (ϑ n ω)) atTop
        (𝓝 (multivariateGaussian 0 (informationMatrix law s θs)⁻¹).toProbabilityMeasure) := by
  have h1 := h.ae_tendsto_posterior 1 hst hθ hϑ hmem
  simpa only [Matrix.one_mul, transpose_one, Matrix.mul_one] using h1

section Sampling

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {ϑ : ∀ n, Ω n → EuclideanSpace ℝ ι}

 
theorem tendsto_measure_posterior (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ)
    (hst : (h.model A).Stays Θ harmonicStep) (hθ : θs ∈ Θ) (hϑ : IsWeaklyConsistent μ Θ ϑ θs)
    {U : Set (ProbabilityMeasure (EuclideanSpace ℝ ι))}
    (hU : U ∈ 𝓝 (multivariateGaussian 0
      (A * (informationMatrix law s θs)⁻¹ * Aᵀ)).toProbabilityMeasure) :
    Tendsto (fun n => μ n {ω | (h.model A).rescaledPosterior (laterSteps harmonicStep n)
      (tailNorm harmonicStep n)⁻¹ (ϑ n ω) ∉ U}) atTop (𝓝 0) :=
  (h.isRegular A).tendsto_measure_rescaledPosterior hst (fun n => (harmonicStep_pos n).le)
    isScale_harmonicStep (fun t => h.continuousWithinAt_form A t hθ)
    (G := (multivariateGaussian 0
      (A * (informationMatrix law s θs)⁻¹ * Aᵀ)).toProbabilityMeasure)
    (fun t => h.charFun_limit A hθ t) hϑ hU

variable [∀ n, IsProbabilityMeasure (μ n)]





theorem tendsto_coverage (h : IsVectorScoreModel law s Θ B C) (A : Matrix ι ι ℝ)
    (hb : IsScale harmonicStep b 1) (hb0 : ∀ᶠ n in atTop, 0 < b n)
    (hst : (h.model A).Stays Θ harmonicStep) (hθ : θs ∈ Θ)
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ)
    (hV : V.PosSemidef) (hVt : 0 < t ⬝ᵥ V *ᵥ t)
    (hAt : 0 < t ⬝ᵥ (A * (informationMatrix law s θs)⁻¹ * Aᵀ) *ᵥ t)
    (hclt : TendstoInDistribution (fun n ω => b n • (ϑ n ω - θs)) atTop id μ
      (multivariateGaussian 0 V)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | ⟪t, θs⟫ ∈ equalTailed
      ((h.model A).directionPosterior (laterSteps harmonicStep n) t (ϑ n ω)) β}) atTop
        (𝓝 (ENNReal.ofReal (2 * stdCDF (√(t ⬝ᵥ (A * (informationMatrix law s θs)⁻¹ * Aᵀ) *ᵥ t /
          t ⬝ᵥ V *ᵥ t) * normalQuantile (1 - β / 2)) - 1))) := by
  have h1 : (multivariateGaussian 0 V).map (fun x => ⟪t, x⟫) =
      gaussianReal 0 (t ⬝ᵥ V *ᵥ t).toNNReal := by
    rw [(measurePreserving_inner_multivariateGaussian hV t).map_eq, inner_zero_right]
  have h2 := (h.isRegular A).tendsto_coverage_gaussian hst (fun n => (harmonicStep_pos n).le)
    hb hb0 (h.continuousWithinAt_form A t hθ) (by rwa [one_mul, h.form_eq A t hθ])
    (isWeaklyConsistent_of_clt hmem (tendsto_abs_scale_atTop hb one_pos) hclt)
    hVt (tendstoInDistribution_inner_smul hclt t h1) hβ
  rwa [one_mul, h.form_eq A t hθ] at h2





theorem tendsto_coverage_nominal (h : IsVectorScoreModel law s Θ B C)
    (hb : IsScale harmonicStep b 1) (hb0 : ∀ᶠ n in atTop, 0 < b n)
    (hst : (h.model A).Stays Θ harmonicStep) (hθ : θs ∈ Θ)
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ)
    (hAV : A * (informationMatrix law s θs)⁻¹ * Aᵀ = V) (hVt : 0 < t ⬝ᵥ V *ᵥ t)
    (hclt : TendstoInDistribution (fun n ω => b n • (ϑ n ω - θs)) atTop id μ
      (multivariateGaussian 0 V)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | ⟪t, θs⟫ ∈ equalTailed
      ((h.model A).directionPosterior (laterSteps harmonicStep n) t (ϑ n ω)) β}) atTop
        (𝓝 (ENNReal.ofReal (1 - β))) := by
  have h1 := h.tendsto_coverage A hb hb0 hst hθ hmem (hAV ▸ h.posSemidef_covariance A hθ) hVt
    (by rwa [hAV]) hclt hβ
  rwa [hAV, div_self hVt.ne', Real.sqrt_one, one_mul,
    stdCDF_normalQuantile (by linarith [hβ.2]) (by linarith [hβ.1]),
    show 2 * (1 - β / 2) - 1 = 1 - β by ring] at h1

end Sampling

end IsVectorScoreModel




theorem exists_posDef_gain {J V : Matrix ι ι ℝ} (hJ : J.PosDef) (hV : V.PosDef) :
    ∃ A : Matrix ι ι ℝ, A.PosDef ∧ A * J⁻¹ * Aᵀ = V := by
  have key {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) : (M * N * M).PosDef := by
    have h1 := hN.mul_mul_conjTranspose_same (B := M) (vecMul_injective_of_isUnit hM.isUnit)
    rwa [hM.isHermitian.eq] at h1
  set R := CFC.sqrt J
  have hR : R.PosDef := hJ.isStrictlyPositive.sqrt.posDef
  have hRR : R * R = J := CFC.sqrt_mul_sqrt_self J hJ.posSemidef.nonneg
  have hW := key hR.inv hV
  set S := CFC.sqrt (R⁻¹ * V * R⁻¹)
  have hS : S.PosDef := hW.isStrictlyPositive.sqrt.posDef
  have hSS : S * S = R⁻¹ * V * R⁻¹ := CFC.sqrt_mul_sqrt_self _ hW.posSemidef.nonneg
  have hA := key hR hS
  have h1 : (R * S * R)ᵀ = R * S * R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hdet : IsUnit R.det := hR.det_pos.ne'.isUnit
  have h2 : R * R⁻¹ = 1 := mul_nonsing_inv _ hdet
  have h3 : R⁻¹ * R = 1 := nonsing_inv_mul _ hdet
  refine ⟨R * S * R, hA, ?_⟩
  rw [h1, ← hRR, Matrix.mul_inv_rev]
  calc R * S * R * (R⁻¹ * R⁻¹) * (R * S * R)
      = R * S * (R * R⁻¹) * (R⁻¹ * R) * S * R := by simp only [Matrix.mul_assoc]
    _ = R * (S * S) * R := by simp only [h2, h3, Matrix.mul_one, Matrix.mul_assoc]
    _ = R * R⁻¹ * V * (R⁻¹ * R) := by simp only [hSS, Matrix.mul_assoc]
    _ = V := by rw [h2, h3, Matrix.one_mul, Matrix.mul_one]

end CovarianceLoss.ParametricLimit
