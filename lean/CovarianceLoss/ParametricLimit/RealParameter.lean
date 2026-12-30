import CovarianceLoss.ParametricLimit.Coverage
import CovarianceLoss.ParametricLimit.HarmonicSteps
























namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.MartingaleArray
open CovarianceLoss.GeneralGains
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {E : Type} [MeasurableSpace E] {law : Kernel ℝ E} {s : ℝ × E → ℝ} {Θ : Set ℝ}
  {B C a V β θs : ℝ} {b : ℕ → ℝ}

 
noncomputable def information (law : Kernel ℝ E) (s : ℝ × E → ℝ) (θ : ℝ) : ℝ :=
  ∫ y, s (θ, y) ^ 2 ∂(law θ)



structure IsScoreModel (law : Kernel ℝ E) (s : ℝ × E → ℝ) (Θ : Set ℝ) (B C : ℝ) : Prop where
  measurable_score : Measurable s
  measurableSet : MeasurableSet Θ
  mean_zero : ∀ θ ∈ Θ, ∫ y, s (θ, y) ∂(law θ) = 0
  information_pos : ∀ θ ∈ Θ, 0 < information law s θ
  continuousWithinAt : ∀ θ ∈ Θ, ContinuousWithinAt (information law s) Θ θ
  nonneg_left : 0 ≤ B
  nonneg_right : 0 ≤ C
  fourth_moment : ∀ θ ∈ Θ, ∫⁻ y, ‖(information law s θ)⁻¹ * s (θ, y)‖ₑ ^ 4 ∂(law θ) ≤
    ENNReal.ofReal (B + C * θ ^ 4)

theorem measurable_information [IsSFiniteKernel law] (hs : Measurable s) :
    Measurable (information law s) :=
  ((hs.pow_const 2).stronglyMeasurable.integral_kernel_prod_right' (κ := law)).measurable

namespace IsScoreModel

variable [IsMarkovKernel law]

 
noncomputable def model (h : IsScoreModel law s Θ B C) : GradientModel ℝ E where
  law := law
  isMarkovKernel_law := inferInstance
  gradient q := (information law s q.1)⁻¹ * s q
  measurable_gradient :=
    ((measurable_information h.measurable_score).comp measurable_fst).inv.mul h.measurable_score

theorem isRegular (h : IsScoreModel law s Θ B C) : h.model.IsRegular Θ B C where
  measurableSet := h.measurableSet
  nonneg_left := h.nonneg_left
  nonneg_right := h.nonneg_right
  mean_zero θ hθ := by
    change ∫ y, (information law s θ)⁻¹ * s (θ, y) ∂(law θ) = 0
    rw [integral_const_mul, h.mean_zero θ hθ, mul_zero]
  fourth_moment θ hθ := by
    rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
    exact h.fourth_moment θ hθ

 
theorem form_eq (h : IsScoreModel law s Θ B C) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Θ) :
    h.model.form t θ = t ^ 2 * (information law s θ)⁻¹ := by
  have hI := (h.information_pos θ hθ).ne'
  have h1 : h.model.form t θ =
      ∫ y, (t ^ 2 * (information law s θ)⁻¹ ^ 2) * s (θ, y) ^ 2 ∂(law θ) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change ((information law s θ)⁻¹ * s (θ, y) * t) ^ 2 = _
    ring
  rw [h1, integral_const_mul]
  change t ^ 2 * (information law s θ)⁻¹ ^ 2 * information law s θ = _
  field_simp

theorem continuousWithinAt_form (h : IsScoreModel law s Θ B C) (t : ℝ) (hθ : θs ∈ Θ) :
    ContinuousWithinAt (h.model.form t) Θ θs :=
  (((h.continuousWithinAt θs hθ).inv₀ (h.information_pos θs hθ).ne').const_mul (t ^ 2)).congr
    (fun _ hx => h.form_eq t hx) (h.form_eq t hθ)

 
theorem charFun_limit (h : IsScoreModel law s Θ B C) {c : ℝ} (hc : 0 ≤ c) (hθ : θs ∈ Θ) (t : ℝ) :
    charFun (gaussianReal 0 (c * (information law s θs)⁻¹).toNNReal) t =
      (Real.exp (-(c * h.model.form t θs / 2)) : ℂ) := by
  rw [h.form_eq t hθ, charFun_gaussianReal, Real.coe_toNNReal _
    (mul_nonneg hc (inv_nonneg.2 (h.information_pos θs hθ).le))]
  push_cast
  congr 1
  ring

variable [StandardBorelSpace E] [Nonempty E]




theorem tendsto_posterior (h : IsScoreModel law s Θ B C) (hst : h.model.Stays Θ harmonicStep)
    (hθ : θs ∈ Θ) {ϑ : ℕ → ℝ} (hϑ : Tendsto ϑ atTop (𝓝 θs)) (hmem : ∀ᶠ n in atTop, ϑ n ∈ Θ) :
    Tendsto (fun n => h.model.rescaledPosterior (laterSteps harmonicStep n)
      (tailNorm harmonicStep n)⁻¹ (ϑ n)) atTop
        (𝓝 (gaussianReal 0 (information law s θs)⁻¹.toNNReal).toProbabilityMeasure) := by
  refine h.isRegular.tendsto_rescaledPosterior_of_tendsto hst (fun n => (harmonicStep_pos n).le)
    isScale_harmonicStep (fun t => h.continuousWithinAt_form t hθ) (fun t => ?_)
    (tendsto_nhdsWithin_iff.2 ⟨hϑ, hmem⟩)
  have h1 := h.charFun_limit zero_le_one hθ t
  rwa [one_mul] at h1



theorem ae_tendsto_posterior (h : IsScoreModel law s Θ B C)
    (hst : h.model.Stays Θ harmonicStep) (hθ : θs ∈ Θ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ϑ : ℕ → Ω → ℝ} (hϑ : ∀ᵐ ω ∂P, Tendsto (fun n => ϑ n ω) atTop (𝓝 θs))
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ϑ n ω ∈ Θ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => h.model.rescaledPosterior (laterSteps harmonicStep n)
      (tailNorm harmonicStep n)⁻¹ (ϑ n ω)) atTop
        (𝓝 (gaussianReal 0 (information law s θs)⁻¹.toNNReal).toProbabilityMeasure) := by
  filter_upwards [hϑ, hmem] with ω h1 h2
  exact h.tendsto_posterior hst hθ h1 h2

section Sampling

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {ϑ : ∀ n, Ω n → ℝ}




theorem tendsto_measure_posterior (h : IsScoreModel law s Θ B C)
    (hst : h.model.Stays Θ harmonicStep) (hθ : θs ∈ Θ) (hϑ : IsWeaklyConsistent μ Θ ϑ θs)
    {U : Set (ProbabilityMeasure ℝ)}
    (hU : U ∈ 𝓝 (gaussianReal 0 (information law s θs)⁻¹.toNNReal).toProbabilityMeasure) :
    Tendsto (fun n => μ n {ω | h.model.rescaledPosterior (laterSteps harmonicStep n)
      (tailNorm harmonicStep n)⁻¹ (ϑ n ω) ∉ U}) atTop (𝓝 0) := by
  refine h.isRegular.tendsto_measure_rescaledPosterior hst (fun n => (harmonicStep_pos n).le)
    isScale_harmonicStep (fun t => h.continuousWithinAt_form t hθ) (fun t => ?_) hϑ hU
  have h1 := h.charFun_limit zero_le_one hθ t
  rwa [one_mul] at h1

variable [∀ n, IsProbabilityMeasure (μ n)]








theorem tendsto_coverage (h : IsScoreModel law s Θ B C) (hb : IsScale harmonicStep b 1)
    (hb0 : ∀ᶠ n in atTop, 0 < b n) (ha : 0 < a) (hV : 0 < V)
    (hst : h.model.Stays Θ fun k => a * harmonicStep k) (hθ : θs ∈ Θ)
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ)
    (hclt : TendstoInDistribution (fun n ω => b n * (ϑ n ω - θs)) atTop id μ
      (gaussianReal 0 V.toNNReal)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | θs ∈ equalTailed
      (h.model.posterior (laterSteps (fun k => a * harmonicStep k) n) (ϑ n ω)) β}) atTop
        (𝓝 (ENNReal.ofReal
          (2 * stdCDF (a * normalQuantile (1 - β / 2) / √(V * information law s θs)) - 1))) := by
  have hI := h.information_pos θs hθ
  have hform : a ^ 2 * 1 * h.model.form 1 θs = a ^ 2 * (information law s θs)⁻¹ := by
    rw [h.form_eq 1 hθ]
    ring
  have hϑ : IsWeaklyConsistent μ Θ ϑ θs :=
    isWeaklyConsistent_of_clt hmem (tendsto_abs_scale_atTop hb one_pos) hclt
  have h1 := h.isRegular.tendsto_coverage_gaussian hst
    (fun n => mul_nonneg ha.le (harmonicStep_pos n).le) (isScale_const_mul hb ha.le) hb0
    (h.continuousWithinAt_form 1 hθ) (by rw [hform]; positivity) hϑ hV
    (tendstoInDistribution_inner_smul hclt 1 (by
      simp only [Real.inner_apply, one_mul, Measure.map_id'])) hβ
  have h2 (n : ℕ) (θ : ℝ) : h.model.directionPosterior
      (laterSteps (fun k => a * harmonicStep k) n) 1 θ =
        h.model.posterior (laterSteps (fun k => a * harmonicStep k) n) θ := by
    simp only [GradientModel.directionPosterior, Real.inner_apply, one_mul, Measure.map_id']
  have h3 : √(a ^ 2 * (information law s θs)⁻¹ / V) = a / √(V * information law s θs) := by
    rw [← div_eq_mul_inv, div_div, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le,
      mul_comm V]
  simp only [h2, hform, h3, Real.inner_apply, one_mul] at h1
  simpa only [div_mul_eq_mul_div] using h1



theorem tendsto_coverage_of_sq_eq (h : IsScoreModel law s Θ B C) (hb : IsScale harmonicStep b 1)
    (hb0 : ∀ᶠ n in atTop, 0 < b n) (ha : 0 < a) (hV : 0 < V)
    (haV : a ^ 2 = V * information law s θs)
    (hst : h.model.Stays Θ fun k => a * harmonicStep k) (hθ : θs ∈ Θ)
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ)
    (hclt : TendstoInDistribution (fun n ω => b n * (ϑ n ω - θs)) atTop id μ
      (gaussianReal 0 V.toNNReal)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | θs ∈ equalTailed
      (h.model.posterior (laterSteps (fun k => a * harmonicStep k) n) (ϑ n ω)) β}) atTop
        (𝓝 (ENNReal.ofReal (1 - β))) := by
  have h1 := h.tendsto_coverage hb hb0 ha hV hst hθ hmem hclt hβ
  rwa [← haV, Real.sqrt_sq ha.le, mul_div_cancel_left₀ _ ha.ne',
    stdCDF_normalQuantile (by linarith [hβ.2]) (by linarith [hβ.1]),
    show 2 * (1 - β / 2) - 1 = 1 - β by ring] at h1





theorem tendsto_coverage_nominal (h : IsScoreModel law s Θ B C) (hb : IsScale harmonicStep b 1)
    (hb0 : ∀ᶠ n in atTop, 0 < b n) (hst : h.model.Stays Θ harmonicStep) (hθ : θs ∈ Θ)
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ)
    (hclt : TendstoInDistribution (fun n ω => b n * (ϑ n ω - θs)) atTop id μ
      (gaussianReal 0 (information law s θs)⁻¹.toNNReal)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | θs ∈ equalTailed
      (h.model.posterior (laterSteps harmonicStep n) (ϑ n ω)) β}) atTop
        (𝓝 (ENNReal.ofReal (1 - β))) := by
  have hI := h.information_pos θs hθ
  have h1 := h.tendsto_coverage_of_sq_eq hb hb0 one_pos (inv_pos.2 hI)
    (by rw [one_pow, inv_mul_cancel₀ hI.ne']) (by simpa only [one_mul] using hst) hθ hmem hclt hβ
  simpa only [one_mul] using h1

end Sampling

end IsScoreModel

end CovarianceLoss.ParametricLimit
