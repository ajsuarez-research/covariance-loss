import CovarianceLoss.TransportRegion.Necessity


























open MeasureTheory ProbabilityTheory Filter Topology Preorder
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

section Line

 
theorem apply_one_eq_zero_or_of_comp_eq_zero {A D : ℝ →L[ℝ] ℝ} (h : A ∘L D = 0) :
    D 1 = 0 ∨ A 1 = 0 := by
  have h1 : A (D 1) = 0 := DFunLike.congr_fun h (1 : ℝ)
  have h2 : A (D 1) = D 1 * A 1 := by
    conv_lhs => rw [← mul_one (D 1), ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h2] at h1
  exact mul_eq_zero.1 h1

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

 
theorem featureCovariance_apply_one {U : Ω → ℝ} (hU : MemLp U 2 μ) :
    featureCovariance μ U 1 = featureVariance μ U := by
  have h := featureCovariance_diagonal hU (1 : ℝ)
  have h1 : ∀ y : ℝ, ⟪(1 : ℝ), y⟫ = y := fun y ↦ by simp
  have h2 : ∀ y : ℝ, ⟪y, (1 : ℝ)⟫ = y := fun y ↦ by simp
  rw [h2] at h
  rw [h]
  exact congrArg (featureVariance μ) (funext fun ω ↦ h1 (U ω))

end Line

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha in
 
theorem featureLoss_eq_residual_apply_one (n : ℕ) (x : Fin n → E) (hf : StronglyMeasurable f)
    (hi : MemLp f 2 (R.opinion n x)) :
    R.featureLoss f n x = n * ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) f -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature f n x)) 1 := by
  have hV := memLp_centeredInitial R ha n x hi
  have hU := memLp_centeredTerminal R ha n x hi
  have hW : MemLp (fun ω ↦ centeredInitial R f n x ω - centeredTerminal R ha f n x ω) 2
      (R.jointLaw ha n x) := hV.sub hU
  have h₀ : (∫ ω, (centeredInitial R f n x ω - centeredTerminal R ha f n x ω)
      ∂R.jointLaw ha n x) = 0 := by
    rw [integral_sub (hV.integrable (by norm_num)) (hU.integrable (by norm_num)),
      integral_centeredInitial R ha n x hi, integral_centeredTerminal R ha n x hi, sub_zero]
  rw [← residual_covariance R ha n x hf hi, covarianceOperator_map_eq_featureCovariance hW h₀,
    featureCovariance_apply_one hW, featureLoss_eq_residual R ha n x hf hi, featureVariance, h₀,
    norm_zero]
  ring

include ha in


theorem ae_terminalFeature_eq_of_apply_one (n : ℕ) (x : Fin n → E) (hf : StronglyMeasurable f)
    (hi : MemLp f 2 (R.opinion n x))
    (h : featureCovariance (continuation (R.future n) x) (R.terminalFeature f n x) 1 = 0) :
    ∀ᵐ y ∂continuation (R.future n) x,
      R.terminalFeature f n x y = ∫ z, f z ∂R.opinion n x := by
  have hU := memLp_centeredTerminal R ha n x hi
  have h₀ := integral_centeredTerminal R ha n x hi
  have hT := (R.stronglyMeasurable_terminalFeature hf n x).measurable
  rw [← terminal_covariance R ha n x hf hi, covarianceOperator_map_eq_featureCovariance hU h₀,
    featureCovariance_apply_one hU, featureVariance, h₀, norm_zero] at h
  have h2 : (∫ ω, ‖centeredTerminal R ha f n x ω‖ ^ 2 ∂R.jointLaw ha n x) = 0 := by
    linarith
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg ‖centeredTerminal R ha f n x ω‖)
    hU.norm.integrable_sq).1 h2
  rw [← R.jointLaw_observations ha n x]
  refine (ae_map_iff measurable_observations.aemeasurable
    (hT (measurableSet_singleton (∫ z, f z ∂R.opinion n x)))).2 ?_
  filter_upwards [h3, centeredTerminal_ae_eq R ha n x hf hi] with ω h3 h4
  have h5 : centeredTerminal R ha f n x ω = 0 := by
    simpa using h3
  rw [h4] at h5
  exact sub_eq_zero.1 h5



theorem loss_zero_or_frozen_of_lower_boundary (n : ℕ) (hn : 1 ≤ n)
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] (x : Fin n → E)
    (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ B)
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h𝒢 : ReverseChain R ha n x f 𝒢)
    (hW :
      let q := R.opinion n x
      let F := fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, f z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature f n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss f n x) :
    R.featureLoss f n x = 0 ∨ ∀ᵐ y ∂continuation (R.future n) x,
      R.terminalFeature f n x y = ∫ z, f z ∂R.opinion n x := by
  have hi : MemLp f 2 (R.opinion n x) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  rcases apply_one_eq_zero_or_of_comp_eq_zero
    (comp_residual_eq_zero_of_lower_boundary R ha n hn x hf hb h𝒢 hW) with h | h
  · exact Or.inl (by rw [featureLoss_eq_residual_apply_one R ha n x hf hi, h, mul_zero])
  · exact Or.inr (ae_terminalFeature_eq_of_apply_one R ha n x hf hi h)




theorem lower_boundary_iff_loss_zero_or_frozen (n : ℕ) (hn : 1 ≤ n)
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] (x : Fin n → E)
    (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ B)
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h𝒢 : ReverseChain R ha n x f 𝒢) :
    (let q := R.opinion n x
     let F := fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, f z ∂q)
     let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature f n x)
     let L' := (stickLaw (a + n) (by positivity) q).map
       (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E))
     let W := Real.sqrt (quadraticTransportSq L L').toReal
     W ^ 2 = R.featureLoss f n x) ↔
      (R.featureLoss f n x = 0 ∨ ∀ᵐ y ∂continuation (R.future n) x,
        R.terminalFeature f n x y = ∫ z, f z ∂R.opinion n x) := by
  have hi : MemLp f 2 (R.opinion n x) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  refine ⟨loss_zero_or_frozen_of_lower_boundary R ha n hn x hf hb h𝒢, fun h ↦ ?_⟩
  rcases h with h | h
  · exact lower_boundary_of_loss_zero R ha n x hf hi h
  · exact lower_boundary_of_frozen R ha n x hf hi h





theorem featureLoss_eq_zero_or_eq_of_lower_boundary (n : ℕ) (hn : 1 ≤ n)
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] (x : Fin n → E)
    (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ B)
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h𝒢 : ReverseChain R ha n x f 𝒢)
    (hW :
      let q := R.opinion n x
      let F := fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, f z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature f n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss f n x) :
    R.featureLoss f n x = 0 ∨
      R.featureLoss f n x = n * ((a + n + 1)⁻¹ * featureVariance (R.opinion n x) f) := by
  have hi : MemLp f 2 (R.opinion n x) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  rcases apply_one_eq_zero_or_of_comp_eq_zero
    (comp_residual_eq_zero_of_lower_boundary R ha n hn x hf hb h𝒢 hW) with h | h
  · exact Or.inl (by rw [featureLoss_eq_residual_apply_one R ha n x hf hi, h, mul_zero])
  · have h1 : ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) f -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature f n x)) 1 =
        (a + n + 1)⁻¹ * featureCovariance (R.opinion n x) f 1 -
          featureCovariance (continuation (R.future n) x) (R.terminalFeature f n x) 1 := rfl
    exact Or.inr (by rw [featureLoss_eq_residual_apply_one R ha n x hf hi, h1, h, sub_zero,
      featureCovariance_apply_one hi])

end Rule

end CovarianceLoss.TransportRegion
