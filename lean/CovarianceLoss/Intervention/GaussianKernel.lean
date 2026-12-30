import CovarianceLoss.TraceVariance
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory TopologicalSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace

 
theorem integral_cos_mul_gaussianReal (t m : ℝ) :
    ∫ x, Real.cos (t * x) ∂(gaussianReal m 1) = Real.exp (-t ^ 2 / 2) * Real.cos (t * m) := by
  have h1 := charFun_gaussianReal (μ := m) (v := 1) t
  rw [charFun_apply_real] at h1
  have h2 : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (gaussianReal m 1) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h3 := Complex.reCLM.integral_comp_comm h2
  have h4 (x : ℝ) : Complex.reCLM (Complex.exp (t * x * Complex.I)) = Real.cos (t * x) := by
    rw [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h5 : ((t : ℝ) * m * Complex.I - ((1 : ℝ≥0) : ℝ) * (t : ℝ) ^ 2 / 2 : ℂ) =
      ((-t ^ 2 / 2 : ℝ) : ℂ) + ((t * m : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  simp only [h4] at h3
  rw [h3, h1, h5, Complex.exp_add, ← Complex.ofReal_exp, Complex.reCLM_apply,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

 

 
noncomputable def gaussianKernel (σ x y : ℝ) : ℝ :=
  Real.exp (-((x - y) ^ 2 / (2 * σ ^ 2)))

theorem gaussianKernel_self (σ x : ℝ) : gaussianKernel σ x x = 1 := by
  simp [gaussianKernel]

theorem gaussianKernel_comm (σ x y : ℝ) : gaussianKernel σ x y = gaussianKernel σ y x := by
  rw [gaussianKernel, gaussianKernel, ← neg_sub y x, neg_sq]

 
theorem gaussianKernel_eq_integral (σ x y : ℝ) : gaussianKernel σ x y =
    ∫ z, (Real.cos (x / σ * z) * Real.cos (y / σ * z) +
      Real.sin (x / σ * z) * Real.sin (y / σ * z)) ∂(gaussianReal 0 1) := by
  have h := integral_cos_mul_gaussianReal ((x - y) / σ) 0
  rw [mul_zero, Real.cos_zero, mul_one] at h
  have h1 : -((x - y) ^ 2 / (2 * σ ^ 2)) = -((x - y) / σ) ^ 2 / 2 := by
    rw [div_pow, mul_comm (2 : ℝ), ← div_div, neg_div]
  rw [gaussianKernel, h1, ← h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [← Real.cos_sub]
  congr 1
  ring

 
noncomputable def gaussianMatrix (σ : ℝ) : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) :=
  .of fun x y => gaussianKernel σ x y • ContinuousLinearMap.id ℝ ℝ

theorem gaussianMatrix_apply (σ x y v : ℝ) :
    gaussianMatrix σ x y v = gaussianKernel σ x y * v := by
  simp [gaussianMatrix]

theorem integrable_cos_mul_cos_add (s t : ℝ) :
    Integrable (fun z => Real.cos (s * z) * Real.cos (t * z) + Real.sin (s * z) * Real.sin (t * z))
      (gaussianReal 0 1) := by
  have h : Integrable (fun z => Real.cos (s * z - t * z)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun z => Real.abs_cos_le_one _)
  exact h.congr (ae_of_all _ fun z => Real.cos_sub _ _)



theorem sum_gaussianKernel_eq_integral (σ : ℝ) (s : Finset ℝ) (v : ℝ → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, gaussianKernel σ y x * v x * v y =
      ∫ z, ((∑ x ∈ s, v x * Real.cos (x / σ * z)) ^ 2 +
        (∑ x ∈ s, v x * Real.sin (x / σ * z)) ^ 2) ∂(gaussianReal 0 1) := by
  have h1 (z : ℝ) : (∑ x ∈ s, v x * Real.cos (x / σ * z)) ^ 2 +
      (∑ x ∈ s, v x * Real.sin (x / σ * z)) ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, (Real.cos (y / σ * z) * Real.cos (x / σ * z) +
        Real.sin (y / σ * z) * Real.sin (x / σ * z)) * (v x * v y) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hi (x y : ℝ) := (integrable_cos_mul_cos_add (y / σ) (x / σ)).mul_const (v x * v y)
  simp only [h1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, ← gaussianKernel_eq_integral, mul_assoc]

 
theorem posSemidef_gaussianMatrix (σ : ℝ) : (gaussianMatrix σ).PosSemidef := by
  refine RKHS.posSemidef_iff_re_sum_kernel'.2 ⟨?_, fun v => ?_⟩
  · refine Matrix.ext fun x y => ?_
    rw [Matrix.conjTranspose_apply, gaussianMatrix, Matrix.of_apply, Matrix.of_apply, star_smul,
      star_trivial, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
      gaussianKernel_comm]
  · have h : (v.sum fun x w => v.sum fun x' w' => ⟪gaussianMatrix σ x' x w, w'⟫) =
        ∑ x ∈ v.support, ∑ y ∈ v.support, gaussianKernel σ y x * v x * v y := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      change ⟪gaussianMatrix σ y x (v x), v y⟫ = _
      rw [gaussianMatrix_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h, sum_gaussianKernel_eq_integral]
    exact integral_nonneg fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)

instance (σ : ℝ) : Fact (gaussianMatrix σ).PosSemidef := ⟨posSemidef_gaussianMatrix σ⟩

 

 
abbrev GaussianRKHS (σ : ℝ) : Type := RKHS.OfKernel (gaussianMatrix σ)

 
noncomputable def gaussianFeature (σ x : ℝ) : GaussianRKHS σ :=
  RKHS.kerFun (GaussianRKHS σ) x 1

theorem gaussianFeature_apply (σ x y : ℝ) : gaussianFeature σ x y = gaussianKernel σ y x := by
  rw [gaussianFeature, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, gaussianMatrix_apply,
    mul_one]

theorem inner_gaussianFeature (σ x y : ℝ) :
    ⟪gaussianFeature σ x, gaussianFeature σ y⟫ = gaussianKernel σ x y := by
  rw [gaussianFeature, gaussianFeature, ← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel,
    gaussianMatrix_apply, RCLike.inner_apply, conj_trivial, one_mul, mul_one, gaussianKernel_comm]

theorem norm_gaussianFeature (σ x : ℝ) : ‖gaussianFeature σ x‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (gaussianFeature σ x)
  rw [inner_gaussianFeature, gaussianKernel_self] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm

 
theorem norm_gaussianFeature_sub_sq (σ x y : ℝ) :
    ‖gaussianFeature σ x - gaussianFeature σ y‖ ^ 2 = 2 - 2 * gaussianKernel σ x y := by
  rw [norm_sub_sq_real, inner_gaussianFeature, norm_gaussianFeature, norm_gaussianFeature]
  ring

 
theorem norm_gaussianFeature_sub_le (σ y z : ℝ) :
    ‖gaussianFeature σ z - gaussianFeature σ y‖ ≤ |σ|⁻¹ * |z - y| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_gaussianFeature_sub_sq, mul_pow, inv_pow, sq_abs, sq_abs, gaussianKernel]
  have h := Real.add_one_le_exp (-((z - y) ^ 2 / (2 * σ ^ 2)))
  have h1 : (σ ^ 2)⁻¹ * (z - y) ^ 2 = 2 * ((z - y) ^ 2 / (2 * σ ^ 2)) := by
    rw [← div_div, div_eq_mul_inv _ (σ ^ 2)]
    ring
  linarith

theorem continuous_gaussianFeature (σ : ℝ) : Continuous (gaussianFeature σ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨|σ|⁻¹, by positivity⟩) fun y z => by
    rw [dist_eq_norm, Real.dist_eq]
    exact norm_gaussianFeature_sub_le σ z y).continuous

 
theorem injective_gaussianFeature {σ : ℝ} (hσ : σ ≠ 0) :
    Function.Injective (gaussianFeature σ) := fun x y h => by
  have h1 := norm_gaussianFeature_sub_sq σ x y
  rw [h, sub_self, norm_zero, gaussianKernel] at h1
  have h2 : Real.exp (-((x - y) ^ 2 / (2 * σ ^ 2))) = 1 := by linarith
  rw [Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · exact absurd h2 (by positivity)

 
instance (σ : ℝ) : SeparableSpace (GaussianRKHS σ) := by
  have h1 : IsSeparable {RKHS.kerFun (GaussianRKHS σ) x v | (x : ℝ) (v : ℝ)} := by
    refine (isSeparable_range (f := fun p : ℝ × ℝ => p.2 • gaussianFeature σ p.1)
      (continuous_snd.smul ((continuous_gaussianFeature σ).comp continuous_fst))).mono ?_
    rintro _ ⟨x, v, rfl⟩
    refine ⟨(x, v), ?_⟩
    simp only [gaussianFeature]
    rw [← map_smul, smul_eq_mul, mul_one]
  have h2 := (h1.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, RKHS.kerFun_dense, Submodule.top_coe] at h2
  exact isSeparable_univ_iff.1 h2

instance (σ : ℝ) : SecondCountableTopology (GaussianRKHS σ) :=
  UniformSpace.secondCountable_of_separable _

noncomputable instance (σ : ℝ) : MeasurableSpace (GaussianRKHS σ) := borel _

instance (σ : ℝ) : BorelSpace (GaussianRKHS σ) := ⟨rfl⟩

 

 
theorem featureCovariance_ne_zero_of_injective {E : Type*} [MeasurableSpace E] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ} (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hi : Function.Injective Φ) {P : Measure E} [IsProbabilityMeasure P]
    (hP : ∀ x, P ≠ Measure.dirac x) : featureCovariance P Φ ≠ 0 := by
  intro h0
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have hm := memLp_two_of_norm_le hΦ hB P
  have h1 := featureCovariance_trace b hm
  have h2 : featureVariance P Φ = 0 := h1.unique (by simp [h0])
  rw [featureVariance_eq hm] at h2
  have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hm.sub (memLp_const _)).norm.integrable_sq).1 h2
  have h4 : ∀ᵐ y ∂P, Φ y = ∫ z, Φ z ∂P := by
    filter_upwards [h3] with y hy
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy))
  obtain ⟨x, hx⟩ := h4.exists
  refine hP x ?_
  have h5 : (id : E → E) =ᵐ[P] fun _ => x := by
    filter_upwards [h4] with y hy using hi (hy.trans hx.symm)
  rw [← Measure.map_id (μ := P), Measure.map_congr h5, Measure.map_const, measure_univ, one_smul]

 
theorem featureCovariance_gaussianFeature_ne_zero {σ : ℝ} (hσ : σ ≠ 0) {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : ∀ x, P ≠ Measure.dirac x) :
    featureCovariance P (gaussianFeature σ) ≠ 0 :=
  featureCovariance_ne_zero_of_injective (continuous_gaussianFeature σ).stronglyMeasurable
    (fun y => (norm_gaussianFeature σ y).le) (injective_gaussianFeature hσ) hP

 

 
theorem conv_gaussianReal_eq_withDensity (P : Measure ℝ) [IsProbabilityMeasure P] {v : ℝ≥0}
    (hv : v ≠ 0) : P ∗ gaussianReal 0 v =
      volume.withDensity fun u => ∫⁻ x, gaussianPDF x v u ∂P := by
  have hm : Measurable (Function.uncurry fun x u => gaussianPDF x v u) := by
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  refine Measure.ext fun s hs => ?_
  rw [Measure.conv, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((by fun_prop : Measurable fun x : ℝ × ℝ => x.1 + x.2) hs),
    withDensity_apply _ hs,
    lintegral_lintegral_swap (f := fun u x => gaussianPDF x v u)
      (hm.comp measurable_swap).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← gaussianReal_apply x hv s, ← zero_add x, ← gaussianReal_map_const_add x, zero_add,
    Measure.map_apply (by fun_prop) hs]
  rfl

 
theorem eq_of_integral_gaussianFeature_eq {σ : ℝ} (hσ : σ ≠ 0) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∫ x, gaussianFeature σ x ∂P = ∫ x, gaussianFeature σ x ∂Q) : P = Q := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩ with hv
  have hv0 : v ≠ 0 := fun h0 => pow_ne_zero 2 hσ (congrArg NNReal.toReal h0)
  have h1 (P : Measure ℝ) [IsProbabilityMeasure P] (u : ℝ) : ∫⁻ x, gaussianPDF x v u ∂P =
      ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ *
        ⟪gaussianFeature σ u, ∫ x, gaussianFeature σ x ∂P⟫) := by
    have hi : Integrable (gaussianFeature σ) P :=
      .of_bound (continuous_gaussianFeature σ).aestronglyMeasurable 1
        (ae_of_all _ fun y => (norm_gaussianFeature σ y).le)
    rw [← integral_inner hi, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((hi.const_inner (𝕜 := ℝ) _).const_mul _)
        (ae_of_all _ fun x => ?_)]
    · refine lintegral_congr fun x => ?_
      rw [gaussianPDF, gaussianPDFReal, inner_gaussianFeature, gaussianKernel, neg_div]
      rfl
    · simp only [Pi.zero_apply, inner_gaussianFeature, gaussianKernel]
      positivity
  have h2 : P ∗ gaussianReal 0 v = Q ∗ gaussianReal 0 v := by
    rw [conv_gaussianReal_eq_withDensity P hv0, conv_gaussianReal_eq_withDensity Q hv0]
    simp only [h1, h]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h3 := congrArg (fun μ : Measure ℝ => charFun μ t) h2
  simp only [charFun_conv] at h3
  refine mul_right_cancel₀ ?_ h3
  rw [charFun_gaussianReal]
  exact Complex.exp_ne_zero _

end CovarianceLoss.Intervention
