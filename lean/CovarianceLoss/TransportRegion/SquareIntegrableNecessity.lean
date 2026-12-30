import CovarianceLoss.TransportRegion.EqualityCriterion
import CovarianceLoss.TransportRegion.SquareIntegrableStep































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






theorem comp_residual_eq_zero_of_ae_deficit (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x))
    (hstep : ∀ k, ∀ᵐ ω ∂R.jointLaw ha n x,
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
        kernelDeficit (R.future n k (history k ω))
          ((R.futureSmoothing n k).sectR (history k ω)) Φ = 0) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 := by
  have hD' : (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) =
      featureCovariance (R.jointLaw ha n x)
        (fun ω ↦ centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) := by
    have hV := memLp_centeredInitial R ha n x hi
    have hU := memLp_centeredTerminal R ha n x hi
    have hW : MemLp (fun ω ↦ centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) 2
        (R.jointLaw ha n x) := hV.sub hU
    have h₀ : (∫ ω, (centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω)
        ∂R.jointLaw ha n x) = 0 := by
      rw [integral_sub (hV.integrable (by norm_num)) (hU.integrable (by norm_num)),
        integral_centeredInitial R ha n x hi, integral_centeredTerminal R ha n x hi, sub_zero]
    rw [← residual_covariance R ha n x hΦ hi,
      covarianceOperator_map_eq_featureCovariance hW h₀]
  have hΘ := TraceClass.memLp_terminalFeature R ha n x hΦ hi
  obtain ⟨A, hA⟩ : ∃ A : H →L[ℝ] H,
      A = featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : H →L[ℝ] H,
      D = (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ - A := ⟨_, rfl⟩
  have hApos : A.IsPositive := hA ▸ featureCovariance_positive _ _
  have hDpos : D.IsPositive := by
    rw [hD, hA, hD']
    exact featureCovariance_positive _ _
  simp only [← hA] at hstep ⊢
  rw [← hD]
  have hDA (h : H) : D (A h) = 0 := by
    refine apply_eq_zero_of_inner_eq_zero hDpos ?_
    have hterm (k : ℕ) : TraceClass.coeff (A h) (A h)
        (((a + n + k + 1) * (a + n + k + 2))⁻¹ •
          ∫ y, TraceClass.pathDeficit R n x Φ k y ∂continuation (R.future n) x) = 0 := by
      have hg : StronglyMeasurable fun z : History (Fin n → E) E k ↦
          TraceClass.coeff (A h) (A h)
            (TraceClass.deficit (R.future n k z) ((R.futureSmoothing n k).sectR z) Φ) :=
        (TraceClass.coeff (A h) (A h)).continuous.comp_stronglyMeasurable
          (stronglyMeasurable_deficit (R.future n k) (R.futureSmoothing n k) hΦ)
      have h0 : ∫ ω, TraceClass.coeff (A h) (A h)
          (TraceClass.deficit (R.future n k (history k ω))
            ((R.futureSmoothing n k).sectR (history k ω)) Φ) ∂R.jointLaw ha n x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hstep k, ae_joint_memLp n R ha x hΦ hi k] with ω hω hmem
        change TraceClass.coeff (A h) (A h)
          (TraceClass.deficit (R.future n k (history k ω))
            ((R.futureSmoothing n k).sectR (history k ω)) Φ) = 0
        rw [coeff_apply, coe_deficit ((R.harmonicSteps n).invariant k _) hmem]
        exact inner_apply_eq_zero_of_comp_eq_zero hApos hω h
      have h1 : ∫ y, TraceClass.coeff (A h) (A h) (TraceClass.pathDeficit R n x Φ k y)
          ∂continuation (R.future n) x =
          ∫ ω, TraceClass.coeff (A h) (A h)
            (TraceClass.deficit (R.future n k (history k ω))
              ((R.futureSmoothing n k).sectR (history k ω)) Φ) ∂R.jointLaw ha n x :=
        (integral_history n R ha x hg).symm
      rw [map_smul, ← (TraceClass.coeff (A h) (A h)).integral_comp_comm
        (integrable_pathDeficit R ha n x hΦ hi k), h1, h0, smul_zero]
    have hsum := (TraceClass.coeff (A h) (A h)).hasSum
      (hasSum_expected_deficit R ha n x hΦ hi)
    simp only [hterm] at hsum
    have hL := hsum.unique hasSum_zero
    rw [coeff_apply, map_sub, map_smul, coe_covariance hi, coe_covariance hΘ, ← hA, ← hD] at hL
    exact hL
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  have hs1 : ⟪A (D u), v⟫ = ⟪D u, A v⟫ := hApos.1 (D u) v
  have hs2 : ⟪D u, A v⟫ = ⟪u, D (A v)⟫ := hDpos.1 u (A v)
  change ⟪A (D u), v⟫ = ⟪(0 : H), v⟫
  rw [hs1, hs2, hDA v, inner_zero_right, inner_zero_left]




theorem comp_residual_eq_zero_of_monotone_supports (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) {Γ₀ : Set (H × H)}
    (hΓ₀ : MonotonePairs Γ₀)
    (hsupp : ∀ j, ((R.jointLaw ha n x).map fun ω : CoupledPath (Fin n → E) E ↦
      ((∫ y, Φ y ∂((latent j ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 :=
  comp_residual_eq_zero_of_ae_deficit R ha n x hΦ hi fun k ↦
    ae_comp_kernelDeficit_eq_zero R ha n x hΦ hi hΓ₀ hsupp k



theorem comp_residual_eq_zero_of_equality_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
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
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 := by
  have h𝒢 := reverseChain_tailField R ha n x hΦ hi
  have hmono := monotonePairs_of_lower_boundary R ha n hn x hΦ hi hW
  have hΓ := monotonePairs_iUnion_support (tailField (Fin n → E) E (ProbabilityMeasure E)) h𝒢.le
    (memLp_centeredInitial R ha n x hi) (memLp_centeredTerminal R ha n x hi)
    (fun k ↦ (h𝒢.centeredTerminal_measurable k).stronglyMeasurable.aestronglyMeasurable)
    (h𝒢.ae_eq_condExp_centeredInitial hΦ hi) hmono
  exact comp_residual_eq_zero_of_monotone_supports R ha n x hΦ hi hΓ
    (fun k ↦ Set.subset_iUnion (fun i ↦ ((R.jointLaw ha n x).map
      fun ω : CoupledPath (Fin n → E) E ↦
        ((∫ y, Φ y ∂((latent i ω : ProbabilityMeasure E) : Measure E)) -
          ∫ v, Φ v ∂R.opinion n x, centeredTerminal R ha Φ n x ω)).support) k)





theorem exists_projection_of_equality_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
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
  (featureCovariance_criterion R ha n x hΦ hi).1
    (comp_residual_eq_zero_of_equality_of_memLp R ha n hn x hΦ hi hW)

include ha in



theorem equality_iff_comp_residual_eq_zero_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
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
  ⟨comp_residual_eq_zero_of_equality_of_memLp R ha n hn x hΦ hi,
    lower_boundary_of_featureCovariance R ha n x hΦ hi⟩





theorem equality_iff_exists_projection_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    (let q := R.opinion n x
     let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
     let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
     let L' := (stickLaw (a + n) (by positivity) q).map
       (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
     let W := Real.sqrt (quadraticTransportSq L L').toReal
     W ^ 2 = R.featureLoss Φ n x) ↔
      ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
        centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) :=
  (equality_iff_comp_residual_eq_zero_of_memLp R ha n hn x hΦ hi).trans
    (featureCovariance_criterion R ha n x hΦ hi)

end CovarianceLoss.TransportRegion
