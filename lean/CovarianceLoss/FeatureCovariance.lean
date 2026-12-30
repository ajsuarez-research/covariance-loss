import CovarianceLoss.BasisVariance
import Mathlib.Probability.Moments.CovarianceBilin

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {E H ι : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {q : Measure E} [IsProbabilityMeasure q]
  {Φ : E → H} {K : Kernel E E} [IsMarkovKernel K]

noncomputable def featureCovariance (q : Measure E) (Φ : E → H) : H →L[ℝ] H :=
  continuousLinearMapOfBilin (covarianceBilin (q.map Φ))

noncomputable def kernelDeficit (q : Measure E) (K : Kernel E E) (Φ : E → H) : H →L[ℝ] H :=
  featureCovariance q Φ - featureCovariance q (fun x ↦ ∫ y, Φ y ∂K x)

omit [IsProbabilityMeasure q] in
theorem featureCovariance_symm (q : Measure E) (Φ : E → H) (u v : H) :
    ⟪featureCovariance q Φ u, v⟫ = ⟪featureCovariance q Φ v, u⟫ := by
  simp only [featureCovariance, continuousLinearMapOfBilin_apply]
  exact covarianceBilin_comm u v

omit [IsProbabilityMeasure q] in
theorem featureCovariance_positive (q : Measure E) (Φ : E → H) :
    (featureCovariance q Φ).IsPositive := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · exact (featureCovariance_symm q Φ u v).trans (real_inner_comm _ _)
  · change 0 ≤ ⟪featureCovariance q Φ u, u⟫
    rw [featureCovariance, continuousLinearMapOfBilin_apply]
    exact covarianceBilin_self_nonneg u

variable [SecondCountableTopology H]

theorem featureCovariance_diagonal (hi : MemLp Φ 2 q) (u : H) :
    ⟪featureCovariance q Φ u, u⟫ = featureVariance q (fun x ↦ ⟪u, Φ x⟫) := by
  have hid : AEStronglyMeasurable (id : H → H) (q.map Φ) :=
    measurable_id.stronglyMeasurable.aestronglyMeasurable
  have ha := hi.aestronglyMeasurable.aemeasurable
  have hm : MemLp id 2 (q.map Φ) := (memLp_map_measure_iff hid ha).2 hi
  have hf : Measurable (fun x : H ↦ ⟪u, x⟫) := by fun_prop
  rw [featureCovariance, continuousLinearMapOfBilin_apply, covarianceBilin_self hm,
    variance_map hf.aemeasurable ha]
  change variance (fun x ↦ ⟪u, Φ x⟫) q = _
  rw [variance_eq_sub (hi.const_inner (𝕜 := ℝ) u)]
  simp only [featureVariance, Pi.pow_apply, Real.norm_eq_abs, sq_abs]

theorem featureCovariance_trace [Countable ι] (b : HilbertBasis ι ℝ H) (hi : MemLp Φ 2 q) :
    HasSum (fun i ↦ ⟪featureCovariance q Φ (b i), b i⟫) (featureVariance q Φ) := by
  simp_rw [featureCovariance_diagonal hi]
  exact featureVariance_trace b hi

theorem kernelDeficit_diagonal (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) (u : H) :
    ⟪kernelDeficit q K Φ u, u⟫ = kernelLoss q K (fun x ↦ ⟪u, Φ x⟫) := by
  have ht := (invariant_variance hK hi).1
  change ⟪featureCovariance q Φ u - featureCovariance q (fun x ↦ ∫ y, Φ y ∂K x) u, u⟫ = _
  rw [inner_sub_left,
    featureCovariance_diagonal hi, featureCovariance_diagonal ht,
    (invariant_variance hK (hi.const_inner (𝕜 := ℝ) u)).2.2.1]
  have hi' : Integrable Φ (K ∘ₘ q) := by
    rw [hK]
    exact hi.integrable (by norm_num)
  have h : (fun x ↦ ⟪u, ∫ y, Φ y ∂K x⟫) =ᵐ[q] fun x ↦ ∫ y, ⟪u, Φ y⟫ ∂K x := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hi'] with x hx
    exact (integral_inner hx _).symm
  simp only [featureVariance, integral_congr_ae h]
  congr 2
  exact integral_congr_ae (h.fun_comp (fun r : ℝ ↦ ‖r‖ ^ 2))

theorem kernelDeficit_positive (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    (kernelDeficit q K Φ).IsPositive := by
  refine ⟨?_, fun u ↦ ?_⟩
  · exact (featureCovariance_positive q Φ).1.sub
      (featureCovariance_positive q (fun x ↦ ∫ y, Φ y ∂K x)).1
  · change 0 ≤ ⟪kernelDeficit q K Φ u, u⟫
    rw [kernelDeficit_diagonal hK hi]
    exact (invariant_variance hK (hi.const_inner (𝕜 := ℝ) u)).2.2.2.1

theorem kernelDeficit_trace [Countable ι] (b : HilbertBasis ι ℝ H)
    (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    HasSum (fun i ↦ ⟪kernelDeficit q K Φ (b i), b i⟫) (kernelLoss q K Φ) := by
  simp_rw [kernelDeficit_diagonal hK hi]
  exact kernelLoss_trace b hK hi


omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H] in
theorem real_polarize (A : H →L[ℝ] H) (ha : A.IsPositive) (u v : H) :
    ⟪A u, v⟫ = (⟪A (u + v), u + v⟫ - ⟪A u, u⟫ - ⟪A v, v⟫) / 2 := by
  have h : ⟪A v, u⟫ = ⟪A u, v⟫ := (ha.1 v u).trans (real_inner_comm _ _)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h]
  ring

theorem kernelDeficit_inner (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) (u v : H) :
    ⟪kernelDeficit q K Φ u, v⟫ = ∫ x, ⟪featureCovariance (K x) Φ u, v⟫ ∂q := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  have hrow : ∀ᵐ x ∂q, MemLp Φ 2 (K x) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp (hi'.integrable (by norm_num)),
      Measure.ae_integrable_of_integrable_comp hi'.norm.integrable_sq] with x hx h₂
    exact (memLp_two_iff_integrable_sq_norm hx.1).2 h₂
  let f (z : H) (x : E) := featureVariance (K x) (fun y ↦ ⟪z, Φ y⟫)
  have hf (z) : Integrable (f z) q := (invariant_variance hK (hi.const_inner (𝕜 := ℝ) z)).2.1
  have hsub : Integrable (fun x ↦ f (u + v) x - f u x) q := (hf _).sub (hf _)
  have h : (fun x ↦ ⟪featureCovariance (K x) Φ u, v⟫) =ᵐ[q]
      fun x ↦ (f (u + v) x - f u x - f v x) / 2 := by
    filter_upwards [hrow] with x hx
    rw [real_polarize _ (featureCovariance_positive (K x) Φ) u v]
    simp only [featureCovariance_diagonal hx, f]
  rw [integral_congr_ae h, integral_div, integral_sub hsub (hf _), integral_sub (hf _) (hf _),
    real_polarize _ (kernelDeficit_positive hK hi) u v]
  simp only [kernelDeficit_diagonal hK hi, kernelLoss, f]

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : Kernel Ω E} [IsMarkovKernel M] {s : ℝ}

theorem featureCovariance_beta (hs : 0 < s) (h : BetaMarginals μ M q s)
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    featureCovariance μ (fun ω ↦ ∫ x, Φ x ∂M ω) = (s + 1)⁻¹ • featureCovariance q Φ := by
  let V (ω : Ω) := ∫ x, Φ x ∂M ω
  have he := mixture_of_rectangles hs (rectangles_of_beta hs h)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [he]
  have hv : MemLp V 2 μ := memLp_feature_mean hiM
  have hmean : (∫ ω, V ω ∂μ) = ∫ x, Φ x ∂q := by
    simpa only [Measure.restrict_univ, he, V] using
      setIntegral_feature_mean (hiM.integrable (by norm_num)) Set.univ
  have hdiag (u : H) :
      ⟪featureCovariance μ V u, u⟫ = ⟪featureCovariance q Φ u, u⟫ / (s + 1) := by
    rw [featureCovariance_diagonal hv, featureCovariance_diagonal hi,
      featureVariance_eq (hv.const_inner (𝕜 := ℝ) u), integral_inner (𝕜 := ℝ) (hv.integrable (by norm_num)), hmean]
    have hsm : StronglyMeasurable (fun x ↦ ⟪u, Φ x⟫) := stronglyMeasurable_const.inner hm
    refine Eq.trans (integral_congr_ae ?_) (variance_of_beta hs h hsm (hi.const_inner (𝕜 := ℝ) u))
    filter_upwards [Measure.ae_integrable_of_integrable_comp (hiM.integrable (by norm_num))]
      with ω hω
    rw [integral_inner (𝕜 := ℝ) hω, integral_inner (𝕜 := ℝ) (hi.integrable (by norm_num))]
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change ⟪featureCovariance μ V u, v⟫ = ⟪(s + 1)⁻¹ • featureCovariance q Φ u, v⟫
  rw [real_inner_smul_left, real_polarize _ (featureCovariance_positive μ V) u v,
    real_polarize _ (featureCovariance_positive q Φ) u v, hdiag, hdiag, hdiag]
  ring

end CovarianceLoss.HilbertCoupling
