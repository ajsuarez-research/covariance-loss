import CovarianceLoss.TraceClass.ReverseLoss
import CovarianceLoss.TransportRegion.ScalarCriterion


































open MeasureTheory ProbabilityTheory Filter Topology Preorder
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in




theorem reverseChain_tailField (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ReverseChain R ha n x Φ (tailField (Fin n → E) E (ProbabilityMeasure E)) where
  antitone := antitone_tailField _ _ _
  le := tailField_le _ _ _
  observed_le := observed_le_tailField _ _ _
  latent_measurable := measurable_latent_tailField le_rfl
  reverse k := condExp_latentMean n R ha x hΦ hi k
  condIndep k := condIndep_tailField (R.coupledStep ha n) (R.latentKernel ha n 0) x k



theorem comp_residual_eq_zero_of_equality (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 :=
  comp_residual_eq_zero_of_lower_boundary R ha n hn x hΦ hb
    (reverseChain_tailField R ha n x hΦ
      (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb))) hW




theorem exists_projection_of_equality (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) :=
  exists_projection_of_lower_boundary R ha n hn x hΦ hb
    (reverseChain_tailField R ha n x hΦ
      (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb))) hW

include ha in


theorem equality_iff_comp_residual_eq_zero (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) :
    (let q := R.opinion n x
     let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
     let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
     let L' := (stickLaw (a + n) (by positivity) q).map
       (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
     let W := Real.sqrt (quadraticTransportSq L L').toReal
     W ^ 2 = R.featureLoss Φ n x) ↔
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
        ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
          featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 :=
  lower_boundary_iff_comp_residual_eq_zero R ha n hn x hΦ hb
    (reverseChain_tailField R ha n x hΦ
      (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)))




theorem equality_iff_exists_projection (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) :
    (let q := R.opinion n x
     let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
     let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
     let L' := (stickLaw (a + n) (by positivity) q).map
       (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
     let W := Real.sqrt (quadraticTransportSq L L').toReal
     W ^ 2 = R.featureLoss Φ n x) ↔
      ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
        centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) :=
  (equality_iff_comp_residual_eq_zero R ha n hn x hΦ hb).trans
    (featureCovariance_criterion R ha n x hΦ
      (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)))

include ha in


theorem scalar_equality_iff_loss_zero_or_frozen (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    {f : E → ℝ} (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ B) :
    (let q := R.opinion n x
     let F := fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, f z ∂q)
     let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature f n x)
     let L' := (stickLaw (a + n) (by positivity) q).map
       (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E))
     let W := Real.sqrt (quadraticTransportSq L L').toReal
     W ^ 2 = R.featureLoss f n x) ↔
      (R.featureLoss f n x = 0 ∨ ∀ᵐ y ∂continuation (R.future n) x,
        R.terminalFeature f n x y = ∫ z, f z ∂R.opinion n x) :=
  lower_boundary_iff_loss_zero_or_frozen R ha n hn x hf hb
    (reverseChain_tailField R ha n x hf
      (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)))

include ha in




theorem scalar_featureLoss_eq_zero_or_eq_of_equality (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    {f : E → ℝ} (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ B)
    (hW :
      let q := R.opinion n x
      let F := fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, f z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature f n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss f n x) :
    R.featureLoss f n x = 0 ∨
      R.featureLoss f n x = n * ((a + n + 1)⁻¹ * featureVariance (R.opinion n x) f) :=
  featureLoss_eq_zero_or_eq_of_lower_boundary R ha n hn x hf hb
    (reverseChain_tailField R ha n x hf
      (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb))) hW

include ha in




theorem scalar_lower_edge_endpoints (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    {f : E → ℝ} (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ B)
    (hW :
      let q := R.opinion n x
      let F := fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, f z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature f n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss f n x) :
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) f)
    0 < σ → R.featureLoss f n x / σ ^ 2 = 0 ∨ R.featureLoss f n x / σ ^ 2 = 1 := by
  intro σ hσ
  have hpos : 0 < n / (a + n + 1) * featureVariance (R.opinion n x) f := Real.sqrt_pos.1 hσ
  have hσ2 : σ ^ 2 = n / (a + n + 1) * featureVariance (R.opinion n x) f := Real.sq_sqrt hpos.le
  rcases scalar_featureLoss_eq_zero_or_eq_of_equality R ha n hn x hf hb hW with h | h
  · exact Or.inl (by rw [h, zero_div])
  · have h1 : (n : ℝ) * ((a + n + 1)⁻¹ * featureVariance (R.opinion n x) f) =
        n / (a + n + 1) * featureVariance (R.opinion n x) f := by ring
    exact Or.inr (by rw [h, hσ2, h1, div_self hpos.ne'])

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem exists_orthogonal_of_comp_eq_zero {A D : H →L[ℝ] H} (hA : A.IsPositive)
    (h : A ∘L D = 0) (hA0 : A ≠ 0) (hD0 : D ≠ 0) : ∃ u v : H, u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫ = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := by
    by_contra hne
    exact hD0 (ContinuousLinearMap.ext fun u ↦ not_not.1 fun hu ↦ hne ⟨u, hu⟩)
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra hne
    exact hA0 (ContinuousLinearMap.ext fun v ↦ not_not.1 fun hv ↦ hne ⟨v, hv⟩)
  have hs : ⟪A v, D u⟫ = ⟪v, A (D u)⟫ := hA.1 v (D u)
  refine ⟨A v, D u, hv, hu, ?_⟩
  rw [hs, show A (D u) = 0 from DFunLike.congr_fun h u, inner_zero_right]

include ha in
 
theorem featureLoss_eq_zero_of_residual_eq_zero (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (h : (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) = 0) :
    R.featureLoss Φ n x = 0 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have htr := residual_trace R ha b n x hΦ hi
  rw [h] at htr
  have hz : (fun i : w ↦ (n : ℝ) * ⟪(0 : H →L[ℝ] H) (b i), b i⟫) = fun _ ↦ 0 := by
    funext i
    rw [show (0 : H →L[ℝ] H) (b i) = 0 from rfl, inner_zero_left, mul_zero]
  rw [hz] at htr
  exact htr.unique hasSum_zero

include ha in


theorem featureLoss_eq_of_terminal_eq_zero (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (h : featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) = 0) :
    R.featureLoss Φ n x = n / (a + n + 1) * featureVariance (R.opinion n x) Φ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have htr := residual_trace R ha b n x hΦ hi
  rw [h, sub_zero] at htr
  have he : (fun i : w ↦ (n : ℝ) *
      ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ) (b i), b i⟫) =
      fun i ↦ (n : ℝ) * (a + n + 1)⁻¹ * ⟪featureCovariance (R.opinion n x) Φ (b i), b i⟫ := by
    funext i
    rw [show ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ) (b i) =
      (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ (b i) from rfl,
      real_inner_smul_left, mul_assoc]
  rw [he] at htr
  rw [htr.unique ((featureCovariance_trace b hi).mul_left ((n : ℝ) * (a + n + 1)⁻¹)),
    div_eq_mul_inv]

include ha in





theorem exists_orthogonal_of_interior_lower_edge (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x)
    (h₀ : 0 < R.featureLoss Φ n x)
    (h₁ : R.featureLoss Φ n x < n / (a + n + 1) * featureVariance (R.opinion n x) Φ) :
    ∃ u v : H, u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫ = 0 := by
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  exact exists_orthogonal_of_comp_eq_zero (featureCovariance_positive _ _)
    (comp_residual_eq_zero_of_equality R ha n hn x hΦ hb hW)
    (fun h ↦ h₁.ne (featureLoss_eq_of_terminal_eq_zero R ha n x hΦ hi h))
    (fun h ↦ h₀.ne' (featureLoss_eq_zero_of_residual_eq_zero R ha n x hΦ hi h))

end CovarianceLoss.TransportRegion
