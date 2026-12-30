import CovarianceLoss.TransportRegion.SquareIntegrableNecessity






















open MeasureTheory ProbabilityTheory Filter Topology Preorder
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha in



theorem scalar_equality_iff_loss_zero_or_frozen_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    {f : E → ℝ} (hf : StronglyMeasurable f) (hi : MemLp f 2 (R.opinion n x)) :
    (let q := R.opinion n x
     let F := fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, f z ∂q)
     let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature f n x)
     let L' := (stickLaw (a + n) (by positivity) q).map
       (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E))
     let W := Real.sqrt (quadraticTransportSq L L').toReal
     W ^ 2 = R.featureLoss f n x) ↔
      (R.featureLoss f n x = 0 ∨ ∀ᵐ y ∂continuation (R.future n) x,
        R.terminalFeature f n x y = ∫ z, f z ∂R.opinion n x) := by
  refine ⟨fun hW ↦ ?_, fun h ↦ ?_⟩
  · rcases apply_one_eq_zero_or_of_comp_eq_zero
      (comp_residual_eq_zero_of_equality_of_memLp R ha n hn x hf hi hW) with h | h
    · exact Or.inl (by rw [featureLoss_eq_residual_apply_one R ha n x hf hi, h, mul_zero])
    · exact Or.inr (ae_terminalFeature_eq_of_apply_one R ha n x hf hi h)
  · rcases h with h | h
    · exact lower_boundary_of_loss_zero R ha n x hf hi h
    · exact lower_boundary_of_frozen R ha n x hf hi h

include ha in




theorem scalar_featureLoss_eq_zero_or_eq_of_equality_of_memLp (n : ℕ) (hn : 1 ≤ n)
    (x : Fin n → E) {f : E → ℝ} (hf : StronglyMeasurable f) (hi : MemLp f 2 (R.opinion n x))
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
  rcases apply_one_eq_zero_or_of_comp_eq_zero
    (comp_residual_eq_zero_of_equality_of_memLp R ha n hn x hf hi hW) with h | h
  · exact Or.inl (by rw [featureLoss_eq_residual_apply_one R ha n x hf hi, h, mul_zero])
  · have h1 : ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) f -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature f n x)) 1 =
        (a + n + 1)⁻¹ * featureCovariance (R.opinion n x) f 1 -
          featureCovariance (continuation (R.future n) x) (R.terminalFeature f n x) 1 := rfl
    exact Or.inr (by rw [featureLoss_eq_residual_apply_one R ha n x hf hi, h1, h, sub_zero,
      featureCovariance_apply_one hi])

include ha in




theorem scalar_lower_edge_endpoints_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    {f : E → ℝ} (hf : StronglyMeasurable f) (hi : MemLp f 2 (R.opinion n x))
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
  rcases scalar_featureLoss_eq_zero_or_eq_of_equality_of_memLp R ha n hn x hf hi hW with h | h
  · exact Or.inl (by rw [h, zero_div])
  · have h1 : (n : ℝ) * ((a + n + 1)⁻¹ * featureVariance (R.opinion n x) f) =
        n / (a + n + 1) * featureVariance (R.opinion n x) f := by ring
    exact Or.inr (by rw [h, hσ2, h1, div_self hpos.ne'])

include ha in





theorem exists_orthogonal_of_interior_lower_edge_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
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
    ∃ u v : H, u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫ = 0 :=
  exists_orthogonal_of_comp_eq_zero (featureCovariance_positive _ _)
    (comp_residual_eq_zero_of_equality_of_memLp R ha n hn x hΦ hi hW)
    (fun h ↦ h₁.ne (featureLoss_eq_of_terminal_eq_zero R ha n x hΦ hi h))
    (fun h ↦ h₀.ne' (featureLoss_eq_zero_of_residual_eq_zero R ha n x hΦ hi h))

end CovarianceLoss.TransportRegion
